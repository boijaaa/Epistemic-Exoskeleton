// 規則73の壁のすぐ内側の並びが、壁の動き40回でもとに戻るくり返しに落ち着けるかを、もれなく追う。
//   g++ -O3 -march=native -fopenmp -std=c++17 -o deep deep.cpp && ./deep results/pattern40.txt | diff - results/deep40.csv
// 出発点は、pattern40.txt の40行の右端200マス。幅1000で残る窓の右端200マスは、この40通りしかない(strip.cpp で確認)。
// 40の場面それぞれに候補の窓を持ち、左へ2マスずつ広げる。x から出て40回後にちょうど x へ戻る道に載る候補だけを残す。
// 場面0の候補が、左端から130マスより奥で2通り以上に分かれたら、別の枝として分ける。
// 窓は左端の256マスだけを持ち、左端の192マスで比べる。それより奥は枝ごとに1通りしかないので、比べなくてよい。
// 1通りしかないことは、毎回その場で確かめる(180マスより奥に違いがあれば止まる)。
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef unsigned long long u;
const int K = 40, M = 4, C = 3;            // 場面の数、持つ語の数、比べる語の数
struct V { u a[M]; };                      // 窓。いちばん下のビットが、いちばん左のマス
struct Branch { vector<V> s[K]; };
typedef vector<vector<int>> E;             // E[x] = 次の場面の、つながる候補の番号
bool same(const V& x, const V& y) { return !memcmp(x.a, y.a, 8 * C); }
bool less_(const V& x, const V& y) { for (int i = 0; i < C; i++) if (x.a[i] != y.a[i]) return x.a[i] < y.a[i]; return false; }
V shl(const V& x, int s) { V r; r.a[0] = x.a[0] << s; for (int i = 1; i < M; i++) r.a[i] = x.a[i] << s | x.a[i - 1] >> (64 - s); return r; }
// 規則73を7段進める。1段ごとに、読む位置が右へ1マスずれる。右端の14マスは決まらないが、比べる範囲の外
V step7(V v) {
    for (int j = 0; j < 7; j++) {
        V w;
        for (int i = 0; i < M; i++) { u h = i + 1 < M ? v.a[i + 1] : 0, b = v.a[i] >> 1 | h << 63, c = v.a[i] >> 2 | h << 62; w.a[i] = ~(v.a[i] | b | c) | (b & (v.a[i] ^ c)); }
        v = w;
    }
    return v;
}
void connect(const Branch& b, E* g) {      // 左の外の3マスを仮に決めて7段進め、次の場面の候補と照らす
    for (int i = 0; i < K; i++) {
        auto &A = b.s[i], &N = b.s[(i + 1) % K]; g[i].assign(A.size(), {});
        for (size_t x = 0; x < A.size(); x++) for (int q : {0, 2, 3, 6, 7}) {   // 奇数番目が黒なら、両どなりも黒
            if (q >= 6 && !(A[x].a[0] & 1)) continue;
            V f = shl(A[x], 3); f.a[0] |= q; f = step7(f);
            auto it = lower_bound(N.begin(), N.end(), f, less_);
            if (it != N.end() && same(*it, f)) { int t = it - N.begin(); auto& v = g[i][x]; if (find(v.begin(), v.end(), t) == v.end()) v.push_back(t); }
        }
    }
}
bool prune(Branch& b, E* g) {              // 40回後に自分へ戻る道に載る候補だけを残す
    vector<char> al[K]; for (int i = 0; i < K; i++) al[i].assign(b.s[i].size(), 1);
    for (int r = 0; r < 3; r++) {          // 先に、来る道や行く道のない候補を落とす(速くするため)
        for (int i = 0; i < K; i++) { int n = (i + 1) % K; vector<char> has(al[n].size()); for (size_t x = 0; x < al[i].size(); x++) if (al[i][x]) for (int t : g[i][x]) has[t] = 1; for (size_t t = 0; t < has.size(); t++) al[n][t] &= has[t]; }
        for (int i = K - 1; i >= 0; i--) { int n = (i + 1) % K; for (size_t x = 0; x < al[i].size(); x++) if (al[i][x]) { bool o = false; for (int t : g[i][x]) o |= al[n][t]; al[i][x] = o; } }
    }
    vector<int> o; for (size_t x = 0; x < al[0].size(); x++) if (al[0][x]) o.push_back(x);
    size_t W = (o.size() + 63) / 64; if (!W) return false;
    // F[i][x]: 場面0のどの候補から x へ来られるか。N[t]: t から場面0(1周後)のどの候補へ行けるか。1候補1ビット
    vector<vector<u>> F(K + 1); for (int i = 0; i <= K; i++) F[i].assign(al[i % K].size() * W, 0);
    vector<u> N(al[0].size() * W, 0);
    for (size_t j = 0; j < o.size(); j++) F[0][o[j] * W + j / 64] |= 1ULL << (j % 64), N[o[j] * W + j / 64] |= 1ULL << (j % 64);
    for (int i = 0; i < K; i++) for (size_t x = 0; x < al[i].size(); x++) if (al[i][x]) for (int t : g[i][x]) if (al[(i + 1) % K][t]) for (size_t k = 0; k < W; k++) F[i + 1][t * W + k] |= F[i][x * W + k];
    vector<char> back(al[0].size()); for (size_t j = 0; j < o.size(); j++) back[o[j]] = F[K][o[j] * W + j / 64] >> (j % 64) & 1;
    for (int i = K - 1; i > 0; i--) {
        vector<u> Q(al[i].size() * W, 0);
        for (size_t x = 0; x < al[i].size(); x++) if (al[i][x]) { u hit = 0; for (int t : g[i][x]) if (i + 1 < K ? al[i + 1][t] : al[0][t]) for (size_t k = 0; k < W; k++) Q[x * W + k] |= N[t * W + k]; for (size_t k = 0; k < W; k++) hit |= Q[x * W + k] & F[i][x * W + k]; al[i][x] = hit != 0; }
        N.swap(Q);
    }
    al[0] = back;
    for (int i = 0; i < K; i++) { vector<V> r; for (size_t x = 0; x < al[i].size(); x++) if (al[i][x]) r.push_back(b.s[i][x]); b.s[i].swap(r); if (b.s[i].empty()) return false; }
    return true;
}
vector<Branch> grow(Branch b) {            // 2マス広げて、残す・分ける
    vector<Branch> out; E g[K];
    for (auto& S : b.s) { vector<V> A; for (auto& x : S) for (int q : {0, 1, 3}) { if (q == 3 && !(x.a[0] & 1)) continue; V y = shl(x, 2); y.a[0] |= q; A.push_back(y); } sort(A.begin(), A.end(), less_); S.swap(A); }
    connect(b, g); if (!prune(b, g)) return out;
    auto far = [](const V& x) { return make_pair(x.a[3], x.a[2] >> 2); };       // 130マスより奥
    set<pair<u, u>> ks; for (auto& x : b.s[0]) ks.insert(far(x));
    if (ks.size() == 1) { out.push_back(b); return out; }
    for (auto& k : ks) { Branch c = b; c.s[0].clear(); for (auto& x : b.s[0]) if (far(x) == k) c.s[0].push_back(x); connect(c, g); if (prune(c, g)) out.push_back(c); }
    return out;
}
int main(int ac, char** av) {
    Branch r; ifstream in(av[1]); string t; const int start = 200;
    for (int i = 0; i < K; i++) { in >> t; V v = {}; for (int j = 0; j < start + 17; j++) if (j < start ? t[t.size() - start + j] == '#' : 0x7501 >> (j - start) & 1) v.a[j / 64] |= 1ULL << (j % 64); r.s[i] = {v}; }
    vector<Branch> B = {r}; puts("width,branches,retained"); printf("%d,1,%d\n", start, K);
    for (int w = start + 2; !B.empty(); w += 2) {
        vector<vector<Branch>> R(B.size());
        #pragma omp parallel for schedule(dynamic)
        for (size_t i = 0; i < B.size(); i++) R[i] = grow(B[i]);
        B.clear(); for (auto& x : R) for (auto& y : x) B.push_back(move(y));
        size_t n = 0;
        for (auto& b : B) for (auto& S : b.s) { n += S.size(); for (auto& x : S) if (x.a[3] != S[0].a[3] || (x.a[2] ^ S[0].a[2]) >> 52) { fputs("180マスより奥に違いがある\n", stderr); return 3; } }
        printf("%d,%zu,%zu\n", w, B.size(), n); fflush(stdout);
    }
}
