// search.cpp の結果を、別の表し方で確かめる。マスではなく「時計の列」のまま調べる。
//   g++ -O3 -march=native -fopenmp -std=c++17 -o search_clocks search_clocks.cpp
//   ./search_clocks 41 44 48 52 56 60 64 68 | diff - results/search_clocks.csv      (30分ほど)
//
// 窓は、壁ぎわの時計 w 個。1個ごとに、次に鳴るまでの段数(0 はいま鳴っている、1、2)を持つ。
// 時計を左へ1個ずつ足していき、ちょうど k 回でもとに戻る道に載る窓だけを残す。k は 127 まで。
// 窓には、壁の始まりの時計2個(4マス)が入っている。だから search.cpp の幅とは、
// 「時計の数×2 − 4」がだいたい同じになる。
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u;
typedef unsigned __int128 Steps;
typedef vector<vector<int>> Graph;

struct Clocks {                    // now: いま鳴っている  two: あと2段で鳴る  どちらでもなければ、次の段で鳴る
    vector<u> now, two;
    bool operator==(const Clocks& o) const { return now == o.now && two == o.two; }
};
struct Hash { size_t operator()(const Clocks& x) const { u h = 1469598103934665603ULL; for (auto* p : {&x.now, &x.two}) for (u v : *p) { h ^= v; h *= 0x9E3779B97F4A7C15ULL; h ^= h >> 29; } return h; } };

const int OUTSIDE[24] = {0,0,1,1,2,2, 0,0,1,1,2,2, 0,0,1,1,2,2, 0,0,1,1,2,2};   // 壁の外側。2個ずつ、3段おきに鳴る

// 左に1個足す
Clocks widen(const Clocks& x, int wait, size_t words) {
    Clocks y{vector<u>(words, 0), vector<u>(words, 0)};
    for (size_t i = 0; i < words; i++) {
        if (i < x.now.size()) { y.now[i] |= x.now[i] << 1; y.two[i] |= x.two[i] << 1; }
        if (i && i - 1 < x.now.size()) { y.now[i] |= x.now[i - 1] >> 63; y.two[i] |= x.two[i - 1] >> 63; }
    }
    if (wait == 0) y.now[0] |= 1;
    if (wait == 2) y.two[0] |= 1;
    return y;
}

// 1段進める。left は、窓のすぐ左の外の時計がいま鳴っているか
Clocks step(const Clocks& x, u left) {
    size_t n = x.now.size();
    Clocks y{vector<u>(n), vector<u>(n)};
    for (size_t i = 0; i < n; i++) {
        u q = x.now[i], l = q << 1 | (i ? x.now[i - 1] >> 63 : left), r = q >> 1 | (i + 1 < n ? x.now[i + 1] << 63 : 0);
        y.two[i] = q & (l ^ r);                            // 片どなりだけが同時に鳴ったら、次は3段後
        y.now[i] = ~(q | x.two[i]);
    }
    return y;
}

Clocks window(const Clocks& x, int w) {                    // 壁は7段で時計2個ぶん外へ動く
    size_t n = x.now.size();
    Clocks y{vector<u>(n), vector<u>(n)};
    for (size_t i = 0; i < n; i++) {
        int lo = 64 * i;
        u mask = lo >= w ? 0 : w - lo < 64 ? (1ULL << (w - lo)) - 1 : ~0ULL;
        y.now[i] = (x.now[i] >> 2 | (i + 1 < n ? x.now[i + 1] << 62 : 0)) & mask;
        y.two[i] = (x.two[i] >> 2 | (i + 1 < n ? x.two[i + 1] << 62 : 0)) & mask;
    }
    return y;
}

Graph reversed(const Graph& g) {
    Graph b(g.size());
    for (size_t i = 0; i < g.size(); i++) for (int t : g[i]) b[t].push_back(i);
    return b;
}

vector<char> on_closed_walk(const Graph& G, int k) {       // 番号が x 以上の窓だけを通り、x から k 歩で x に戻る道
    Graph B = reversed(G);
    int m = G.size();
    vector<char> keep(m, 0);
    #pragma omp parallel
    {
        vector<Steps> from(m, 0), to(m, 0);
        vector<int> a, b, now, next;
        vector<char> mine(m, 0);
        #pragma omp for schedule(dynamic, 16)
        for (int x = 0; x < m; x++) {
            from[x] = 1; a = {x}; b.clear(); now = {x};
            for (int r = 1; r <= k && !now.empty(); r++) {
                next.clear();
                for (int y : now) for (int t : G[y]) if (t >= x && !(from[t] >> r & 1)) { if (!from[t]) a.push_back(t); from[t] |= (Steps)1 << r; next.push_back(t); }
                now.swap(next);
            }
            if (from[x] >> k & 1) {                        // 逆向きには、残りの歩数で x から来られる窓だけをたどる
                to[x] = 1; b = {x}; now = {x};
                for (int r = 1; r <= k; r++) {
                    next.clear();
                    for (int y : now) for (int t : B[y]) if (t >= x && (from[t] >> (k - r) & 1) && !(to[t] >> r & 1)) { if (!to[t]) b.push_back(t); to[t] |= (Steps)1 << r; next.push_back(t); }
                    now.swap(next);
                }
                for (int y : b) mine[y] = 1;
            }
            for (int y : a) from[y] = 0;
            for (int y : b) to[y] = 0;
        }
        #pragma omp critical
        for (int i = 0; i < m; i++) keep[i] |= mine[i];
    }
    return keep;
}

void search(int k) {
    vector<Clocks> S;
    for (int w = 1;; w++) {
        size_t words = (w + 30) / 64 + 1;
        vector<Clocks> A;
        if (w == 1) A.push_back({{1}, {0}});               // 壁の始まりの時計は、いつもこの段に鳴る
        else for (auto& x : S) for (int s = 0; s < 3; s++) A.push_back(widen(x, s, words));
        S.clear();
        int n = A.size();
        unordered_map<Clocks, int, Hash> id;
        id.reserve(2 * n);
        for (int i = 0; i < n; i++) id[A[i]] = i;
        Graph g(n);
        #pragma omp parallel for schedule(dynamic, 64)
        for (int i = 0; i < n; i++) {
            Clocks e = A[i];
            for (int j = 0; j < 24; j++) {
                int p = w + j;
                if (p / 64 >= (int)words) break;
                if (OUTSIDE[j] == 0) e.now[p / 64] |= 1ULL << (p % 64);
                if (OUTSIDE[j] == 2) e.two[p / 64] |= 1ULL << (p % 64);
            }
            vector<Clocks> now = {e};
            for (int t = 0; t < 7; t++) {                  // 左の外の時計が効くのは、左端の時計が鳴った段だけ
                vector<Clocks> next;
                for (auto& x : now) for (u left = 0; left <= (x.now[0] & 1); left++) next.push_back(step(x, left));
                now.swap(next);
            }
            for (auto& x : now) {
                auto it = id.find(window(x, w));
                if (it != id.end() && find(g[i].begin(), g[i].end(), it->second) == g[i].end()) g[i].push_back(it->second);
            }
        }
        Graph b = reversed(g);
        vector<char> alive(n, 1);
        vector<int> out(n), in(n), todo, nodes, place(n, -1);
        for (int i = 0; i < n; i++) { out[i] = g[i].size(); in[i] = b[i].size(); if (!out[i] || !in[i]) { alive[i] = 0; todo.push_back(i); } }
        while (!todo.empty()) {                            // 行き止まりを順に落とす
            int x = todo.back(); todo.pop_back();
            for (int y : g[x]) if (alive[y] && --in[y] == 0) { alive[y] = 0; todo.push_back(y); }
            for (int y : b[x]) if (alive[y] && --out[y] == 0) { alive[y] = 0; todo.push_back(y); }
        }
        for (int x = 0; x < n; x++) if (alive[x]) { place[x] = nodes.size(); nodes.push_back(x); }
        int m = nodes.size();
        vector<char> keep(m, 1);
        if (w >= 19 && (w % 4 == 0 || m < 20000)) {
            Graph G(m);
            for (int i = 0; i < m; i++) for (int t : g[nodes[i]]) if (place[t] >= 0) G[i].push_back(place[t]);
            keep = on_closed_walk(G, k);
        }
        for (int i = 0; i < m; i++) if (keep[i]) S.push_back(move(A[nodes[i]]));
        if (w % 10 == 0) fprintf(stderr, "%d回 時計%d個: 候補 %d 残り %zu\n", k, w, n, S.size());
        if (S.empty()) { printf("%d,%d,%d\n", k, w, n); fflush(stdout); return; }
    }
}

int main(int ac, char** av) {
    puts("moves,clocks,candidates");                       // 1つも残らなくなった時計の数と、そこでの候補の数
    for (int i = 1; i < ac; i++) {
        int k = atoi(av[i]);
        if (k < 1 || k > 127) { fprintf(stderr, "k は 1 から 127 まで\n"); return 1; }
        search(k);
    }
}
