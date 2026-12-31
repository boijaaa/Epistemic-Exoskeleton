// Adapted for shift defects from boijaaa/Epistemic-Exoskeleton,
// experiments/v12_against_the_rule/conspiracy/quiet.cpp
// Supply all recurrent states of the m-clock ring on stdin, including smaller periods.
#ifdef NDEBUG
#error Do not disable assertions
#endif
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

int main(int ac,char**av){
 make_walls();m=atoi(av[1]);full=(1<<m)-1;
 string w;vector<Ring> rings;while(cin>>w){assert(w.size()==m);Ring b{0,0};for(int i=0;i<m;i++){
 b.first|=(w[i]=='0')<<i;b.second|=(w[i]=='2')<<i;}rings.push_back(b);}
 assert(!rings.empty());sort(rings.begin(),rings.end());phases(rings);
 auto O=orbits();
 long long total=0, left=0;int longest=0, height=0, maxA=0, mx=atoi(av[2]);
 cerr<<"rings "<<rings.size()<<" orbits "<<O.size()<<" to "<<mx<<endl;
 #pragma omp parallel for schedule(dynamic,1) reduction(+:total,left) reduction(max:longest,height,maxA)
 for(int o=0;o<(int)O.size();o++){
  vector<State>A;
  for(int q:O[o])A.push_back({q,0,0});
  for(int r=0;r<=mx;r++){
    if(r)A=widen(A,r);
    if(A.empty())break;
    maxA=max(maxA,int(A.size()));total+=A.size();
    height=max(height,r);
    Index ix(A);
    for(int s=0;s<7;s++)for(int k:against_wall(A,ix,r,s)) {
       if(k<0)left++;else longest=max(longest,k);
    }
  }
 }
 cout<<m<<","<<rings.size()<<","<<O.size()<<","<<height<<","<<total<<","<<maxA<<","<<longest<<","<<left<<endl;
}
