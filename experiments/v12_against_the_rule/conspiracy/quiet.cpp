// 規則73の静かな並び(時間がたつと同じ形に戻る並び)を全部数え、壁と同じ速さで右へ広がれるかを調べる。
//   g++ -O3 -march=native -fopenmp -std=c++17 -o quiet quiet.cpp
//   ./quiet kinds 16           静かな並びの一覧と、でたらめな相手にぶつけたときの境目の速さ
//   ./quiet spread 16 200000   相手を選べるとき、広がり続ける見込みが残るか。本物の壁が相手ならどうか
//   ./quiet hope 1122 37       本物の壁が相手のとき、見込みの残る形が、壁が1回動くごとにどれだけ減るか
//
// 時計は、次に鳴るまでの段数 0(いま鳴っている)、1、2 で表す。鳴ったとき、両どなりのうちちょうど
// 1つが同時に鳴っていれば次は2、そうでなければ1になる(../clocks/)。時計1個は2マスにあたる。
//
// 静かな並び V は、m 個の時計をくり返したもの。左に V を限りなく並べ、右に別の並びを置く。
// 境目を offset 0 とし、壁と同じ速さ(7段で時計2個)で枠を右へ動かす。V が広がり続けるとは、
// 枠の左がいつまでも V のままでいることをいう。
//   状態 = (枠から見た V の位相, 枠の右の窓 x[0..r-1])
// 窓の右の外には何が来てもよいことにして、くり返し通れる状態だけを残し、窓を右へ1個ずつ広げる。
// 境目が V と違う瞬間を含む輪だけを残す。型があるなら、枠の取り方をうまく選べば、その輪に必ず入る。
#include <bits/stdc++.h>
using namespace std;
typedef unsigned u;
typedef unsigned long long L64;
typedef unsigned __int128 U;
typedef pair<u, u> Ring;                                   // n: いま鳴っている  t: あと2段。下のビットほど左

int m; u full;                                             // 輪の時計の個数

inline u turn(u x, int k) { k %= m; return k ? (x >> k | x << (m - k)) & full : x; }   // 左へ k 個ずらす
inline Ring step(Ring s) {                                 // 輪を1段動かす
    u l = turn(s.first, m - 1), r = turn(s.first, 1);
    return {~(s.first | s.second) & full, s.first & (l ^ r)};
}
string text(U n, U t, int len) { string s; for (int i = 0; i < len; i++) s += n >> i & 1 ? '0' : t >> i & 1 ? '2' : '1'; return s; }
string text(Ring s) { return text(s.first, s.second, m); }

// ---- 静かな並びを全部

vector<Ring> recurrent(int size) {                         // 時間がたつと自分に戻る状態。空間のくり返しが m より短いものは除く
    m = size; full = (1u << m) - 1;
    u N = 1; for (int i = 0; i < m; i++) N *= 3;
    auto decode = [&](u x) { Ring s{0, 0}; for (int i = 0; i < m; i++, x /= 3) { if (x % 3 == 0) s.first |= 1u << i; if (x % 3 == 2) s.second |= 1u << i; } return s; };
    vector<u> to(N), in(N, 0);
    #pragma omp parallel for
    for (u x = 0; x < N; x++) { Ring s = step(decode(x)); u y = 0; for (int i = m - 1; i >= 0; i--) y = 3 * y + (s.first >> i & 1 ? 0 : s.second >> i & 1 ? 2 : 1); to[x] = y; }
    for (u x = 0; x < N; x++) in[to[x]]++;
    vector<char> gone(N, 0); vector<u> todo;
    for (u x = 0; x < N; x++) if (!in[x]) todo.push_back(x);
    while (!todo.empty()) { u x = todo.back(); todo.pop_back(); gone[x] = 1; if (--in[to[x]] == 0) todo.push_back(to[x]); }
    vector<Ring> out;
    for (u x = 0; x < N; x++) if (!gone[x]) {
        Ring s = decode(x); bool shorter = false;
        for (int d = 1; d < m; d++) if (m % d == 0 && turn(s.first, d) == s.first && turn(s.second, d) == s.second) shorter = true;
        if (!shorter) out.push_back(s);
    }
    sort(out.begin(), out.end());
    return out;
}

struct Kind { string name; Ring first; int period; };
// 横ずらしと時間のずれで重なるものを1種類とみなす。名前は、いちばん小さい書き方
vector<Kind> kinds(const vector<Ring>& all, map<Ring, int>& of) {
    vector<Kind> K; of.clear();
    for (const Ring& s0 : all) if (!of.count(s0)) {
        Kind k{string(m, '9'), s0, 0}; Ring s = s0;
        do {
            for (int d = 0; d < m; d++) { Ring q{turn(s.first, d), turn(s.second, d)}; of[q] = K.size(); if (text(q) < k.name) { k.name = text(q); k.first = q; } }
            s = step(s); k.period++;
        } while (s != s0);
        K.push_back(k);
    }
    vector<int> order(K.size()), place(K.size()); iota(order.begin(), order.end(), 0);
    sort(order.begin(), order.end(), [&](int a, int b) { return K[a].name < K[b].name; });
    vector<Kind> S; for (size_t i = 0; i < order.size(); i++) { place[order[i]] = i; S.push_back(K[order[i]]); }
    for (auto& q : of) q.second = place[q.second];
    return S;
}

// ---- でたらめな相手にぶつける。境目が動く速さ(1段あたりのマス。マイナスは押し負け)

double duel(const Kind& k, int T, int tries) {
    const int left = T + 2 * m + 40, N = left + T / 2 + 40;
    mt19937_64 rng(73); double sum = 0;
    vector<unsigned char> a(N + 2), b(N + 2), c(N + 2);
    auto run = [&](vector<unsigned char>& x) {
        x[0] = x[N + 1] = 1;
        for (int j = 1; j <= N; j++) c[j] = x[j] ? x[j] - 1 : 1 + ((x[j - 1] == 0) ^ (x[j + 1] == 0));
        x.swap(c);
    };
    for (int q = 0; q < tries; q++) {
        int d = rng() % m;
        for (int j = 0; j < N; j++) { int i = (j + d) % m; a[j + 1] = k.first.first >> i & 1 ? 0 : k.first.second >> i & 1 ? 2 : 1; b[j + 1] = j < left ? a[j + 1] : rng() % 3; }
        auto edge = [&]() { int e = 1; while (e <= N && a[e] == b[e]) e++; return e; };   // 左から見て、初めて違う所
        int from = 0;
        for (int s = 0; s < T; s++) { run(a); run(b); if (s + 1 == T / 5) from = edge(); }
        sum += 2.0 * (edge() - from) / (T - T / 5);
    }
    return sum / tries;
}

// ---- 壁と同じ速さで広がれるか

struct Phase { bool last[7], first[7]; int next; Ring after; };   // offset -1 と 0 の V が鳴るか、7段後の V(枠を動かす前)
struct State { int p; U n, t; };
inline bool operator==(const State& x, const State& y) { return x.p == y.p && x.n == y.n && x.t == y.t; }

struct Index {                                             // 状態 -> 番号
    const vector<State>& A; vector<int> slot; L64 mask;
    static L64 hash(const State& s) { L64 h = s.p * 0x9E3779B97F4A7C15ULL; for (L64 x : {(L64)s.n, (L64)(s.n >> 64), (L64)s.t, (L64)(s.t >> 64)}) { h ^= x; h *= 0xC2B2AE3D27D4EB4FULL; h ^= h >> 29; } return h ^ h >> 32; }
    Index(const vector<State>& a) : A(a) { L64 size = 16; while (size < 2 * a.size()) size *= 2; mask = size - 1; slot.assign(size, -1); for (size_t i = 0; i < a.size(); i++) { L64 h = hash(a[i]) & mask; while (slot[h] >= 0) h = (h + 1) & mask; slot[h] = i; } }
    int find(const State& s) const { for (L64 h = hash(s) & mask; slot[h] >= 0; h = (h + 1) & mask) if (A[slot[h]] == s) return slot[h]; return -1; }
};

vector<Ring> V; vector<Phase> P;                           // 静かな状態と、それぞれの7段

void phases(const vector<Ring>& all) {
    V = all; P.assign(all.size(), {});
    for (size_t i = 0; i < all.size(); i++) {
        Ring s = all[i];
        for (int k = 0; k < 7; k++) { P[i].last[k] = s.first >> (m - 1) & 1; P[i].first[k] = s.first & 1; s = step(s); }
        P[i].after = s;
        Ring q{turn(s.first, 2), turn(s.second, 2)};
        P[i].next = lower_bound(all.begin(), all.end(), q) - all.begin();
        assert(all[P[i].next] == q);
    }
}
inline bool joins(const Phase& q, U n, U t) {              // 新しく枠の左に入る2個が V と同じか
    for (int j = 0; j < 2; j++) if ((bool)(n >> j & 1) != (bool)(q.after.first >> (j % m) & 1) || (bool)(t >> j & 1) != (bool)(q.after.second >> (j % m) & 1)) return false;
    return true;
}
inline bool differs(const State& s) { return (bool)(s.n & 1) != (bool)(V[s.p].first & 1) || (bool)(s.t & 1) != (bool)(V[s.p].second & 1); }

void successors(const State& s, int r, const Index& index, vector<int>& out) {   // 右の外は何でもよい
    out.clear();
    const Phase& q = P[s.p]; const int len = r + 2; const U mask = ((U)1 << len) - 1;
    static thread_local vector<pair<U, U>> now, next;
    now.clear();
    for (int x = 0; x < 3; x++) for (int y = 0; y < 3; y++) now.push_back({s.n | (U)(x == 0) << r | (U)(y == 0) << (r + 1), s.t | (U)(x == 2) << r | (U)(y == 2) << (r + 1)});
    for (int k = 0; k < 7 && !now.empty(); k++) {
        next.clear();
        for (auto& z : now) {
            if (q.last[k] && (bool)(z.first & 1) != q.first[k]) continue;        // V のいちばん右の時計が狂う
            for (int w = 0; w < (z.first >> (len - 1) & 1 ? 2 : 1); w++) {
                U two = z.first & ((z.first << 1 | (U)q.last[k]) ^ (z.first >> 1 | (U)w << (len - 1)));
                next.push_back({~(z.first | z.second) & mask, two & mask});
            }
        }
        sort(next.begin(), next.end()); next.erase(unique(next.begin(), next.end()), next.end());
        now.swap(next);
    }
    for (auto& z : now) if (joins(q, z.first, z.second)) { int j = index.find({q.next, z.first >> 2, z.second >> 2}); if (j >= 0) out.push_back(j); }
    sort(out.begin(), out.end()); out.erase(unique(out.begin(), out.end()), out.end());
}

// 窓を1個広げ、境目が V と違う瞬間を含む輪(強連結成分)に載る状態だけを残す
vector<State> widen(const vector<State>& A, int r) {
    vector<State> B; B.reserve(3 * A.size());
    for (auto& a : A) for (int d = 0; d < 3; d++) B.push_back({a.p, a.n | (U)(d == 0) << (r - 1), a.t | (U)(d == 2) << (r - 1)});
    Index index(B); const int n = B.size();
    vector<long> at(1, 0); vector<int> to, out;
    for (auto& b : B) { successors(b, r, index, out); to.insert(to.end(), out.begin(), out.end()); at.push_back(to.size()); }
    vector<int> low(n), num(n, -1), stack; vector<char> done(n, 0), keep(n, 0); vector<pair<int, long>> call; int count = 0;
    for (int s = 0; s < n; s++) if (num[s] < 0) {
        num[s] = low[s] = count++; stack.push_back(s); call.push_back({s, at[s]});
        while (!call.empty()) {
            int x = call.back().first;
            if (call.back().second < at[x + 1]) {
                int y = to[call.back().second++];
                if (num[y] < 0) { num[y] = low[y] = count++; stack.push_back(y); call.push_back({y, at[y]}); }
                else if (!done[y]) low[x] = min(low[x], num[y]);
                continue;
            }
            call.pop_back();
            if (!call.empty()) low[call.back().first] = min(low[call.back().first], low[x]);
            if (low[x] != num[x]) continue;
            vector<int> part; int y;
            do { y = stack.back(); stack.pop_back(); done[y] = 1; part.push_back(y); } while (y != x);
            bool loop = part.size() > 1 || find(to.begin() + at[x], to.begin() + at[x + 1], x) != to.begin() + at[x + 1];
            if (loop && any_of(part.begin(), part.end(), [&](int z) { return differs(B[z]); })) for (int z : part) keep[z] = 1;
        }
    }
    vector<State> C; for (int i = 0; i < n; i++) if (keep[i]) C.push_back(B[i]);
    return C;
}

U wall_n[7], wall_t[7];                                    // 段のずれ 0..6 のときの、本物の壁。内側によらず決まっている部分18個
void make_walls() {
    for (int s = 0; s < 7; s++) {
        vector<int> x(60), y(60);
        for (int i = 0; i < 60; i++) x[i] = i == 0 ? 0 : (i - 1) % 6 / 2;
        for (int k = 0; k < s; k++) { for (int i = 0; i < 59; i++) y[i] = x[i] ? x[i] - 1 : ((i ? x[i - 1] == 0 : false) == (x[i + 1] == 0)) ? 1 : 2; y[59] = 0; x = y; }
        wall_n[s] = wall_t[s] = 0;                         // ずれ4からは、始まりの時計が内側の影響を受けるので、その右から
        for (int i = 0; i < 18; i++) { int v = x[i + (s >= 4)]; if (v == 0) wall_n[s] |= (U)1 << i; if (v == 2) wall_t[s] |= (U)1 << i; }
    }
}

// 窓の右を本物の壁でふさぐ。それぞれの状態が、見込みの残る状態のまま何回進めるか。いつまでも進めるなら -1
vector<int> against_wall(const vector<State>& A, const Index& index, int r, int s) {
    vector<int> next(A.size(), -1), len(A.size(), -2);
    const U mask = ((U)1 << (r + 18)) - 1, inside = ((U)1 << r) - 1;
    for (size_t i = 0; i < A.size(); i++) {
        const Phase& q = P[A[i].p]; U n = A[i].n | wall_n[s] << r, t = A[i].t | wall_t[s] << r; bool ok = true;
        for (int k = 0; k < 7 && ok; k++) {
            ok = !q.last[k] || (bool)(n & 1) == q.first[k];
            U two = n & ((n << 1 | (U)q.last[k]) ^ n >> 1); n = ~(n | t) & mask; t = two & mask;
        }
        if (!ok || !joins(q, n, t)) continue;
        n >>= 2; t >>= 2;
        if ((n >> r ^ wall_n[s]) & 31 || (t >> r ^ wall_t[s]) & 31) continue;
        next[i] = index.find({q.next, n & inside, t & inside});
    }
    for (size_t i = 0; i < A.size(); i++) if (len[i] == -2) {
        vector<int> path; int x = i;
        while (x >= 0 && len[x] == -2) { len[x] = -3; path.push_back(x); x = next[x]; }
        int k = x < 0 ? -1 : len[x] == -3 ? -9 : len[x] == -1 ? -9 : len[x];
        for (int j = path.size() - 1; j >= 0; j--) len[path[j]] = k == -9 ? -1 : ++k;
    }
    return len;
}

vector<vector<int>> orbits() {                             // 枠といっしょに動かしたとき、同じ輪に入る位相
    vector<char> seen(V.size(), 0); vector<vector<int>> O;
    for (size_t i = 0; i < V.size(); i++) if (!seen[i]) { O.push_back({}); for (int x = i; !seen[x]; x = P[x].next) { seen[x] = 1; O.back().push_back(x); } }
    return O;
}

int main(int ac, char** av) {
    string mode = ac > 1 ? av[1] : "";
    make_walls();
    if (mode == "kinds" && ac == 3) {
        puts("cells,pattern,period,speed");
        for (int size = 1; size <= atoi(av[2]); size++) {
            map<Ring, int> of; vector<Kind> K = kinds(recurrent(size), of); vector<double> v(K.size());
            #pragma omp parallel for schedule(dynamic)
            for (size_t i = 0; i < K.size(); i++) v[i] = duel(K[i], 2000, 20);
            for (size_t i = 0; i < K.size(); i++) printf("%d,%s,%d,%.3f\n", 2 * m, K[i].name.c_str(), K[i].period, v[i]);
            fflush(stdout);
        }
    } else if (mode == "spread" && ac == 4) {
        const size_t limit = atoll(av[3]);
        puts("cells,pattern,placement,phases,seen,at4,at8,at12,left,standing,longest");
        for (int size = 1; size <= atoi(av[2]); size++) {
            map<Ring, int> of; vector<Ring> all = recurrent(size); vector<Kind> K = kinds(all, of); phases(all);
            vector<vector<int>> O = orbits(); vector<pair<string, string>> line(O.size());
            #pragma omp parallel for schedule(dynamic, 1)
            for (size_t o = 0; o < O.size(); o++) {
                vector<State> A; string name(m, '9');
                for (int x : O[o]) { A.push_back({x, 0, 0}); name = min(name, text(V[x])); }
                size_t at[3] = {0, 0, 0}; long standing = 0; int r = 0, longest = 0;
                auto wall = [&]() { Index index(A); for (int s = 0; s < 7; s++) for (int k : against_wall(A, index, r, s)) { if (k < 0) standing++; else longest = max(longest, k); } };
                wall();                                    // V のすぐ右が壁
                while (!A.empty() && 3 * A.size() <= limit && r < 100) {
                    A = widen(A, ++r);
                    if (r % 4 == 0 && r <= 12) at[r / 4 - 1] = A.size();
                    wall();
                }
                char tail[200]; snprintf(tail, 200, "%zu,%d,%zu,%zu,%zu,%zu,%ld,%d", O[o].size(), r, at[0], at[1], at[2], A.size(), standing, longest);
                line[o] = {K[of[V[O[o][0]]]].name + "," + name, tail};
            }
            sort(line.begin(), line.end());
            for (auto& x : line) printf("%d,%s,%s\n", 2 * m, x.first.c_str(), x.second.c_str());
            fflush(stdout);
        }
    } else if (mode == "hope" && ac == 4) {
        string name = av[2]; int R = atoi(av[3]); vector<Ring> all = recurrent(name.size()); phases(all);
        vector<State> A;
        for (auto& o : orbits()) if (any_of(o.begin(), o.end(), [&](int x) { return text(V[x]) == name; })) for (int x : o) A.push_back({x, 0, 0});
        for (int r = 1; r <= R; r++) A = widen(A, r);
        Index index(A);
        puts("shift,moves,left");
        for (int s = 0; s < 7; s++) { map<int, long> c; for (int k : against_wall(A, index, R, s)) c[k]++; long sum = A.size(); for (int k = 0; sum > 0; k++) { printf("%d,%d,%ld\n", s, k, sum); if (!c.count(k) && c.count(-1) && sum == c[-1]) break; sum -= c[k]; } }
    } else { fprintf(stderr, "使い方は、始めの説明を見てください\n"); return 1; }
}
