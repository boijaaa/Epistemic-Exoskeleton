// Adapted from boijaaa/Epistemic-Exoskeleton experiments/v12_against_the_rule/clocks/search.cpp.
// Bidirectional walk filter, capped at width 94 to reproduce the partial k=72 run.
// 考え方は ../voyager/strip.cpp と同じ。壁のすぐ内側の幅 w マスを「窓」とよぶ。窓の左の外には
// 何が来てもよいことにして、もとに戻れる窓だけを残す。窓を左へ2マスずつ広げていき、
// 1つも残らなくなれば、その回数のくり返しはない。
// 違うのは残し方。strip.cpp は「k 回以下で戻れる窓」を残した。ここでは、ちょうど k 回で戻る道に
// 載る窓だけを残す。k の約数の回数で戻る窓も、くり返せば k 回で戻るので、これに含まれる。
// k は 127 まで。
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u;
typedef unsigned __int128 Steps;   // 歩数の集まり。下から r 番目のビットが「r 歩」
typedef vector<u> Row;             // マスの並び。いちばん下のビットが、いちばん左のマス
typedef vector<vector<int>> Graph;

const u WALL = 0x7501;             // 壁の先頭から右の17マス  #.......#.#.###..

struct Hash { size_t operator()(const Row* x) const { u h = 1469598103934665603ULL; for (u v : *x) { h ^= v; h *= 0x9E3779B97F4A7C15ULL; h ^= h >> 29; } return h; } };
struct Same { bool operator()(const Row* a, const Row* b) const { return *a == *b; } };

// 右へ s マスずらす (0 < s < 64)
Row shifted(const Row& x, int s, size_t words) {
    Row r(words, 0);
    for (size_t i = 0; i < words; i++) {
        if (i < x.size()) r[i] |= x[i] << s;
        if (i && i - 1 < x.size()) r[i] |= x[i - 1] >> (64 - s);
    }
    return r;
}

// 規則73を7段進める。1段ごとに、読む位置が右へ1マスずれる
void step7(Row& v) {
    size_t n = v.size();
    for (int j = 0; j < 7; j++)
        for (size_t i = 0; i < n; i++) {
            u h = i + 1 < n ? v[i + 1] : 0, a = v[i], b = a >> 1 | h << 63, c = a >> 2 | h << 62;
            v[i] = ~(a | b | c) | (b & (a ^ c));
        }
}

// 壁が1回動いた(7段たった)あとに、どの窓になれるか。左の外の3マスは、ありうる5通りを全部試す
Graph successors(const vector<Row>& A, int w, size_t words) {
    int n = A.size();
    unordered_map<const Row*, int, Hash, Same> id;
    id.reserve(2 * n);
    for (int i = 0; i < n; i++) id[&A[i]] = i;
    Graph g(n);
    #pragma omp parallel for schedule(dynamic, 64)
    for (int i = 0; i < n; i++) {
        Row e = A[i];
        for (int j = 0; j < 17; j++) if (WALL >> j & 1) e[(w + j) / 64] |= 1ULL << ((w + j) % 64);
        e = shifted(e, 3, words);
        for (u q : {0, 2, 3, 6, 7}) {                      // 奇数番目のマスが黒なら、両どなりも黒
            if (q >= 6 && !(A[i][0] & 1)) continue;
            Row f = e;
            f[0] |= q;
            step7(f);
            for (size_t j = 0; j < words; j++) {           // 右の壁の部分を消して、窓だけにする
                int lo = 64 * j;
                if (lo >= w) f[j] = 0; else if (w - lo < 64) f[j] &= (1ULL << (w - lo)) - 1;
            }
            auto it = id.find(&f);
            if (it != id.end() && find(g[i].begin(), g[i].end(), it->second) == g[i].end()) g[i].push_back(it->second);
        }
    }
    return g;
}

Graph reversed(const Graph& g) {
    Graph b(g.size());
    for (size_t i = 0; i < g.size(); i++) for (int t : g[i]) b[t].push_back(i);
    return b;
}

// ちょうど k 歩でもとに戻る道に載る窓。exact が偽なら、行き止まりの窓だけを落とす。
// 窓を1つ選び、それを通る道を全部調べたら、その窓を外す。そのせいで行き止まりになった窓も外す。
// ある道に載る窓のうち、最初に外されるのは、選ばれた窓のはずである。ほかの窓が残っているあいだ、
// 道の上の窓は行き止まりにならないからである。だから、その道はそのときに必ず見つかる。
vector<char> on_closed_walk(const Graph& G, const Graph& B, int k, bool exact) {
    int m = G.size();
    vector<char> keep(m, 0), alive(m, 1);
    vector<Steps> from(m, 0), to(m, 0);                    // 選んだ窓から何歩で来られるか / 何歩で行けるか
    vector<int> out(m), in(m), a, b, now, next, todo;
    for (int i = 0; i < m; i++) {
        out[i] = G[i].size(); in[i] = B[i].size();
        if (!out[i] || !in[i]) { alive[i] = 0; todo.push_back(i); }
    }
    set<pair<long, int>> order;                            // 出入りの多い窓から選ぶと、早く片づく
    bool ordered = false;
    auto lose = [&](int y, vector<int>& d) {               // 窓 y の出口か入口が1つ減る
        if (ordered) order.erase({-(long)out[y] * in[y], y});
        d[y]--;
        if (!out[y] || !in[y]) { alive[y] = 0; todo.push_back(y); }
        else if (ordered) order.insert({-(long)out[y] * in[y], y});
    };
    auto trim = [&] {
        while (!todo.empty()) {
            int y = todo.back(); todo.pop_back();
            for (int t : G[y]) if (alive[t]) lose(t, in);
            for (int t : B[y]) if (alive[t]) lose(t, out);
        }
    };
    trim();
    if (!exact) return alive;
    for (int i = 0; i < m; i++) if (alive[i]) order.insert({-(long)out[i] * in[i], i});
    ordered = true;
    while (!order.empty()) {
        int x = order.begin()->second;
        int h=k/2;
        auto reach=[&](const Graph& adj,vector<Steps>& seen,vector<int>& visit,int l){
           seen[x]=1; visit.clear(); visit.push_back(x);
           now.clear(); now.push_back(x);
           for(int j=1;j<=l&&!now.empty();j++){
              next.clear(); Steps flag=(Steps)1<<j;
              for(int y:now)for(int t:adj[y]) if(alive[t]&&!(seen[t]&flag)){
                 if(!seen[t])visit.push_back(t);
                 seen[t]|=flag;next.push_back(t);
              }
              now.swap(next);
           }
        };
        reach(G,from,a,h); reach(B,to,b,k-h);
        vector<int> meet;
        for(int y:now)if(from[y]>>h&1)meet.push_back(y);
        if(!meet.empty()){
           auto trace=[&](const Graph& adj,vector<Steps>& seen,int l){
             now=meet;
             for(int y:meet)keep[y]=1;
             for(int j=l;j>0;j--){
                next.clear(); Steps flag=(Steps)1<<(j-1);
                for(int y:now)for(int t:adj[y])if(seen[t]&flag){
                   keep[t]=1;seen[t]^=flag;next.push_back(t);
                }
                now.swap(next);
             }
           };
           trace(B,from,h);trace(G,to,k-h);
        }
        for(int y:a)from[y]=0;
        for(int y:b)to[y]=0;
        order.erase(order.begin());
        alive[x] = 0; todo = {x};
        trim();
    }
    return keep;
}

void search(int k) {
    vector<Row> S = {Row(1, 0)};
    for (int w = 2; w<=94; w += 2) {
        size_t words = (w + 20) / 64 + 1;
        vector<Row> A;
        for (const Row& x : S) for (u q : {0, 1, 3}) {     // 左へ2マス足す。奇数番目が黒なら、両どなりも黒
            if (q == 3 && w > 2 && !(x[0] & 1)) continue;
            Row y = shifted(x, 2, words);
            y[0] |= q;
            A.push_back(move(y));
        }
        S.clear();
        Graph g = successors(A, w, words);
        // 窓が多いときは、道の長さを8マスごとに調べる。そのあいだは残しすぎるが、消しすぎることはない
        bool exact = w >= 28 && (w<=60 || w%8==0 || A.size()<20000);
        vector<char> keep = on_closed_walk(g, reversed(g), k, exact);
        for (size_t i = 0; i < A.size(); i++) if (keep[i]) S.push_back(move(A[i]));
        if (true) fprintf(stderr, "%d回 幅%d: 候補 %zu 残り %zu\n", k, w, A.size(), S.size());
        if (S.empty()) { printf("%d,%d,%zu\n", k, w, A.size()); fflush(stdout); return; }
    }
}

int main(int ac, char** av) {
    puts("moves,width,candidates");                        // 1つも残らなくなった幅と、そこでの候補の数
    for (int i = 1; i < ac; i++) {
        int k = atoi(av[i]);
        if (k < 1 || k > 127) { fprintf(stderr, "k は 1 から 127 まで\n"); return 1; }
        search(k);
    }
}

