// 規則73の「2枚の壁」。足す型があるなら必ずできるはずの形を、周期を決めずに調べる。
//   g++ -O3 -march=native -fopenmp -std=c++17 -o two_walls two_walls.cpp
//   ./two_walls stand 7 19     前に本物の壁がいても、いつまでも続く組があるか(乱れ7個まで、右へ19個まで)
//   ./two_walls head 8 7       ニセの壁の頭を避け続ける組があるか(乱れ8個まで、左を7個深く見る)
//   ./two_walls last 11        前に本物の壁がいるとき、最長で何回もつか(乱れなし、右へ11個まで)
//
// 時計は、次に鳴るまでの段数 0(いま鳴っている)、1、2 で表す。鳴ったとき、両どなりのうちちょうど
// 1つが同時に鳴っていれば次は2、そうでなければ1になる(../clocks/)。
//
// 比べるのは2つの模様。a は壁を持つ模様、b はそれを横へずらした相手。a の壁の始まりを offset 0 とし、
// a の段が 7m+3 のときだけを見る。壁は7段で2個ぶん右へ動くので、枠も2個ずつ右へ動かす。
//   ・offset 0 から右の a は、いつも 0,0,0,1,1,2,2,0,0,1,1,2,2,... (壁と外側)
//   ・offset -(w+1) から左では、a と b がずっと同じ。w が「乱れ」の幅
// 状態は、a の窓 -(w+L)..-1 と、b の窓 -w..r。窓の外は、何が来てもよいことにする。
// 前にも後ろにも限りなく続けられる状態だけを残す。
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u;
typedef unsigned __int128 U;

struct State { u an, at, bn, bt; };                        // n: いま鳴っている  t: あと2段。下のビットほど左
inline bool operator<(const State& x, const State& y) { return tie(x.an, x.at, x.bn, x.bt) < tie(y.an, y.at, y.bn, y.bt); }
inline bool operator==(const State& x, const State& y) { return x.an == y.an && x.at == y.at && x.bn == y.bn && x.bt == y.bt; }

int w, L, r;                                               // 乱れの幅、左に深く見る個数、b の窓の右端
bool with_b = true;                                        // 偽なら、a だけの窓を調べる
int front = -1;                                            // 0..6 なら、b の右は本物の壁。数は、壁の段のずれ
u front_n, front_t;                                        // その壁の、内側によらず決まっている部分16個
u wall_n, wall_t;                                          // a の壁と外側16個

int outside(int o) { return o == 0 ? 0 : (o - 1) % 6 / 2; } // 壁の始まりから右へ o 個目

template <class T> inline void step(T& n, T& t, int len, bool left, bool right) {
    T l = n << 1 | (T)left, rt = n >> 1 | (T)right << (len - 1);
    T two = n & (l ^ rt);
    n = ~(n | t) & (((T)1 << len) - 1);
    t = two;
}

void set_front(int s) {                                    // 段のずれ s のときの、前の壁
    front = s;
    if (s < 0) return;
    vector<int> x(40), y(40);
    for (int i = 0; i < 40; i++) x[i] = outside(i);
    for (int k = 0; k < s; k++) {
        for (int i = 0; i < 39; i++) y[i] = x[i] ? x[i] - 1 : ((i ? x[i - 1] == 0 : false) == (x[i + 1] == 0)) ? 1 : 2;
        y[39] = 0; x = y;
    }
    front_n = front_t = 0;                                 // ずれ4からは、始まりの時計が内側の影響を受けるので、その右から
    for (int i = 0; i < 16; i++) { int v = x[i + (s >= 4)]; if (v == 0) front_n |= 1ULL << i; if (v == 2) front_t |= 1ULL << i; }
}

struct Pair { u an, at; U bn, bt; };

// 壁が1回動いた(7段たった)あとの状態を全部
void successors(const State& s, vector<State>& out) {
    out.clear();
    const int LA = w + L, na = LA + 13, nb0 = with_b ? w + r + 1 : 0;
    static thread_local vector<Pair> now, next;
    now.clear();
    Pair p{s.an | wall_n << LA, s.at | wall_t << LA, s.bn, s.bt};
    p.an &= (1ULL << na) - 1; p.at &= (1ULL << na) - 1;
    int nb = 0;
    if (with_b && front >= 0) { nb = nb0 + 16; p.bn |= (U)front_n << nb0; p.bt |= (U)front_t << nb0; now.push_back(p); }
    else if (with_b) {                                     // 右へ2個、全部の場合を足しておく
        nb = nb0 + 2;
        for (int x = 0; x < 3; x++) for (int y = 0; y < 3; y++) {
            Pair q = p;
            if (x == 0) q.bn |= (U)1 << nb0; if (x == 2) q.bt |= (U)1 << nb0;
            if (y == 0) q.bn |= (U)1 << (nb0 + 1); if (y == 2) q.bt |= (U)1 << (nb0 + 1);
            now.push_back(q);
        }
    } else now.push_back(p);
    for (int k = 0; k < 7; k++) {
        next.clear();
        for (const Pair& q : now) {
            bool common = q.an >> (L - 1) & 1;             // 共通の、いちばん右の時計(offset -(w+1))
            if (with_b && common && (q.an >> L & 1) != (u)(q.bn & 1)) continue;   // 違いが共通の時計に伝わる
            int lefts = q.an & 1 ? 2 : 1, rights = with_b && front < 0 && (q.bn >> (nb - 1) & 1) ? 2 : 1;
            for (int x = 0; x < lefts; x++) {
                Pair z = q;
                step(z.an, z.at, na, x, false);
                if (!with_b) { next.push_back(z); continue; }
                for (int y = 0; y < rights; y++) { Pair v = z; v.bn = q.bn; v.bt = q.bt; step(v.bn, v.bt, nb, common, y); next.push_back(v); }
            }
        }
        now.swap(next);
        if (now.empty()) return;
    }
    const u ma = (1ULL << LA) - 1;
    const U mb = ((U)1 << nb0) - 1;
    for (const Pair& q : now) {
        if (((q.an >> (LA + 2)) ^ wall_n) & 15 || ((q.at >> (LA + 2)) ^ wall_t) & 15) continue;       // a の壁が続いていない
        if (with_b) {
            if (front >= 0 && ((((u)(q.bn >> (nb0 + 2))) ^ front_n) & 63 || (((u)(q.bt >> (nb0 + 2))) ^ front_t) & 63)) continue;  // 前の壁が続いていない
            if (((q.an >> L) ^ (u)q.bn) & 3 || ((q.at >> L) ^ (u)q.bt) & 3) continue;                 // 新しく共通になる2個
        }
        out.push_back({q.an >> 2 & ma, q.at >> 2 & ma, (u)(q.bn >> 2 & mb), (u)(q.bt >> 2 & mb)});
    }
    sort(out.begin(), out.end());
    out.erase(unique(out.begin(), out.end()), out.end());
}

struct Graph { vector<long> at; vector<int> to; };         // at[i]..at[i+1] が、i の行き先

struct Index {                                             // 状態 -> 番号
    const vector<State>& A; vector<int> slot; u mask;
    static u hash(const State& s) { u h = s.an * 0x9E3779B97F4A7C15ULL; h ^= h >> 31; h = (h + s.at) * 0xC2B2AE3D27D4EB4FULL; h ^= h >> 29; h = (h + s.bn) * 0x165667B19E3779F9ULL; h ^= h >> 32; h = (h + s.bt) * 0x9E3779B97F4A7C15ULL; return h ^ h >> 29; }
    Index(const vector<State>& a) : A(a) { u size = 16; while (size < 2 * a.size()) size *= 2; mask = size - 1; slot.assign(size, -1); for (size_t i = 0; i < a.size(); i++) { u h = hash(a[i]) & mask; while (slot[h] >= 0) h = (h + 1) & mask; slot[h] = i; } }
    int find(const State& s) const { for (u h = hash(s) & mask; slot[h] >= 0; h = (h + 1) & mask) if (A[slot[h]] == s) return slot[h]; return -1; }
};

Graph build(const vector<State>& A) {
    Index index(A);
    const long n = A.size(), block = 4096, blocks = (n + block - 1) / block;
    vector<vector<int>> part(blocks), size(blocks);
    #pragma omp parallel
    {
        vector<State> out;
        #pragma omp for schedule(dynamic)
        for (long b = 0; b < blocks; b++) for (long i = b * block; i < min(n, (b + 1) * block); i++) {
            successors(A[i], out);
            int k = 0;
            for (const State& s : out) { int j = index.find(s); if (j >= 0) { part[b].push_back(j); k++; } }
            size[b].push_back(k);
        }
    }
    Graph g; g.at.reserve(n + 1); g.at.push_back(0);
    for (auto& v : size) for (int k : v) g.at.push_back(g.at.back() + k);
    g.to.reserve(g.at.back());
    for (auto& v : part) { g.to.insert(g.to.end(), v.begin(), v.end()); vector<int>().swap(v); }
    return g;
}

Graph reversed(const Graph& g) {
    long n = g.at.size() - 1;
    Graph b; b.at.assign(n + 1, 0); b.to.resize(g.to.size());
    for (int t : g.to) b.at[t + 1]++;
    for (long i = 0; i < n; i++) b.at[i + 1] += b.at[i];
    vector<long> p(b.at.begin(), b.at.end() - 1);
    for (long i = 0; i < n; i++) for (long e = g.at[i]; e < g.at[i + 1]; e++) b.to[p[g.to[e]]++] = i;
    return b;
}

// 行き止まりの状態を落とし続けて、前にも後ろにも限りなく続けられる状態だけを残す
vector<char> endless(const Graph& g, vector<char> alive) {
    long n = g.at.size() - 1;
    Graph b = reversed(g);
    vector<int> out(n, 0), in(n, 0), todo;
    for (long i = 0; i < n; i++) if (alive[i]) for (long e = g.at[i]; e < g.at[i + 1]; e++) if (alive[g.to[e]]) { out[i]++; in[g.to[e]]++; }
    for (long i = 0; i < n; i++) if (alive[i] && (!out[i] || !in[i])) { alive[i] = 0; todo.push_back(i); }
    while (!todo.empty()) {
        int x = todo.back(); todo.pop_back();
        for (long e = g.at[x]; e < g.at[x + 1]; e++) { int y = g.to[e]; if (alive[y] && --in[y] == 0) { alive[y] = 0; todo.push_back(y); } }
        for (long e = b.at[x]; e < b.at[x + 1]; e++) { int y = b.to[e]; if (alive[y] && --out[y] == 0) { alive[y] = 0; todo.push_back(y); } }
    }
    return alive;
}

vector<State> trimmed(const vector<State>& A) {
    vector<char> keep = endless(build(A), vector<char>(A.size(), 1));
    vector<State> S;
    for (size_t i = 0; i < A.size(); i++) if (keep[i]) S.push_back(A[i]);
    return S;
}

// a だけの窓を、壁から左へ1個ずつ深くして作る。いちばん左を下のビットに置く
vector<State> windows(int depth) {
    int w0 = w, L0 = L;
    vector<State> S = {{0, 0, 0, 0}};
    with_b = false; w = 0;
    for (int d = 1; d <= depth; d++) {
        vector<State> A;
        for (const State& s : S) for (int v = 0; v < 3; v++) A.push_back({s.an << 1 | (v == 0), s.at << 1 | (v == 2), 0, 0});
        L = d; S = trimmed(A);
    }
    with_b = true; w = w0; L = L0;
    return S;
}

// b の窓を、左から1個ずつ右へ広げる
vector<State> widen(const vector<State>& S) {
    vector<State> A; A.reserve(3 * S.size());
    for (const State& s : S) for (int v = 0; v < 3; v++) A.push_back({s.an, s.at, s.bn | (u)(v == 0) << (w + r), s.bt | (u)(v == 2) << (w + r)});
    return A;
}

// いちばん長い道の長さ(状態の数)。閉じた道が残っていれば -1
long longest(const Graph& g, const vector<char>& alive, vector<int>* each = nullptr) {
    long n = g.at.size() - 1, best = 0, done = 0, all = 0;
    Graph b = reversed(g);
    vector<int> out(n, 0), len(n, 0), todo;
    for (long i = 0; i < n; i++) if (alive[i]) { all++; for (long e = g.at[i]; e < g.at[i + 1]; e++) out[i] += alive[g.to[e]]; if (!out[i]) { len[i] = 1; todo.push_back(i); } }
    while (!todo.empty()) {
        int x = todo.back(); todo.pop_back(); done++; best = max(best, (long)len[x]);
        for (long e = b.at[x]; e < b.at[x + 1]; e++) { int y = b.to[e]; if (!alive[y]) continue; len[y] = max(len[y], len[x] + 1); if (--out[y] == 0) todo.push_back(y); }
    }
    if (each) *each = len;
    return done == all ? best : -1;
}

int main(int ac, char** av) {
    for (int i = 0; i < 16; i++) { if (outside(i) == 0) wall_n |= 1ULL << i; if (outside(i) == 2) wall_t |= 1ULL << i; }
    string mode = ac > 1 ? av[1] : "";
    if (mode == "stand" && ac == 4) {
        w = atoi(av[2]); L = 2; int R = atoi(av[3]);
        if (w + R + 3 > 64) { fprintf(stderr, "広すぎる\n"); return 1; }
        puts("disorder,right,open_states,standing");       // 乱れの幅、右へ見た個数、右が自由なときに残る状態の数、前に壁があるときに残る状態の数(ずれ0〜6の合計)
        vector<State> S = windows(w + L);
        for (r = -w; r <= R; r++) {
            S = trimmed(widen(S));
            if (r < 0) continue;                           // r=-1 でずれ0なら、前の壁は a の壁そのもの。0から始める
            long standing = 0;
            for (int s = 0; s < 7; s++) { set_front(s); standing += trimmed(S).size(); }
            set_front(-1);
            printf("%d,%d,%zu,%ld\n", w, r, S.size(), standing); fflush(stdout);
        }
    } else if (mode == "head" && ac == 4) {
        w = atoi(av[2]); L = atoi(av[3]);
        vector<State> S = windows(w + L);
        for (r = -w; r <= 3; r++) S = trimmed(widen(S));
        r = 3;
        Graph g = build(S);
        vector<char> no_head(S.size());
        for (size_t i = 0; i < S.size(); i++) no_head[i] = (S[i].bn >> w & 7) != 7;     // offset 0,1,2 が同時に鳴っていない
        long left = 0; for (char c : endless(g, no_head)) left += c;
        puts("disorder,deep,states,without_head,longest_gap");
        printf("%d,%d,%zu,%ld,%ld\n", w, L, S.size(), left, longest(g, no_head));
    } else if (mode == "last" && ac == 3) {                // 全部の並びから出発する
        w = 0; L = 2; int R = atoi(av[2]);
        puts("right,shift,longest");
        for (r = 1; r <= R; r++) for (int s = 0; s < 7; s++) {
            set_front(s);
            long N = 1; for (int i = 0; i < L + r + 1; i++) N *= 3;
            vector<State> A(N);
            #pragma omp parallel for
            for (long i = 0; i < N; i++) { State x{0, 0, 0, 0}; long y = i; for (int k = 0; k < L; k++, y /= 3) { x.an |= (u)(y % 3 == 0) << k; x.at |= (u)(y % 3 == 2) << k; } for (int k = 0; k <= r; k++, y /= 3) { x.bn |= (u)(y % 3 == 0) << k; x.bt |= (u)(y % 3 == 2) << k; } A[i] = x; }
            long m = longest(build(A), vector<char>(N, 1));
            printf("%d,%d,%ld\n", r, s, m < 0 ? -1 : m - 1); fflush(stdout);
        }
    } else { fprintf(stderr, "使い方は、始めの説明を見てください\n"); return 1; }
}
