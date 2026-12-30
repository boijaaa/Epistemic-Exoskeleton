// 規則73の壁のすぐ内側の並びが、壁の動き k 回以下のくり返しに落ち着けるかを調べる。
//   g++ -O3 -std=c++17 -o strip strip.cpp && ./strip 39 | diff - results/strip39.csv
//   ./strip 40 1896 | diff - results/strip40.csv   (幅1896までで止める。10分ほど)
//   ./strip 40 1000 right200.txt   (幅1000で残った窓の、右端200マスだけを書き出す。deep.cpp の出発点の確認用)
// 調べ方は ../classification/wall73.py と同じ。窓の幅を2マスずつ左へ広げ、
// 長さ k 以下の閉路に載る窓だけを残す。1つも残らなければ、その長さのくり返しはない。
// 違いは2つ。長い整数を自前の配列で持つことと、幅120から先では閉路の長さを8マスごとに調べること。
// あいだの幅では、どの閉路にも載らない窓だけを落とす。残しすぎることはあっても、消しすぎることはない。
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u;
const int N = 32;              // 最大 64*32 マス
struct V { u a[N]; };          // 窓。いちばん下のビットが、いちばん左のマス
int L = 1;                     // いま使っている語の数
bool operator==(const V& x, const V& y) { return !memcmp(x.a, y.a, 8 * L); }
struct H { size_t operator()(const V& x) const { u h = 1469598103934665603ULL; for (int i = 0; i < L; i++) { h ^= x.a[i]; h *= 0x9E3779B97F4A7C15ULL; h ^= h >> 29; } return h; } };
V shl(const V& x, int s) { V r; memset(&r, 0, sizeof r); for (int i = L - 1; i >= 0; i--) { r.a[i] = x.a[i] << s; if (i) r.a[i] |= x.a[i - 1] >> (64 - s); } return r; }
// 規則73を7段進める。1段ごとに、読む位置が右へ1マスずれる
V step7(V v) {
    for (int j = 0; j < 7; j++) {
        V w; memset(&w, 0, sizeof w);
        for (int i = 0; i < L; i++) { u h = i + 1 < L ? v.a[i + 1] : 0, b = v.a[i] >> 1 | h << 63, c = v.a[i] >> 2 | h << 62; w.a[i] = ~(v.a[i] | b | c) | (b & (v.a[i] ^ c)); }
        v = w;
    }
    return v;
}
int main(int ac, char** av) {
    int k = atoi(av[1]), last = ac > 2 ? atoi(av[2]) : 1960;
    V z; memset(&z, 0, sizeof z); vector<V> S = {z};
    puts("width,candidates,retained,shortest");
    for (int w = 2; w <= last; w += 2) {
        L = (w + 20) / 64 + 1;
        vector<V> A;           // 左に2マス足した候補。奇数番目が黒なら、両どなりも黒
        for (auto& x : S) for (int q : {0, 1, 3}) { if (q == 3 && w > 2 && !(x.a[0] & 1)) continue; V y = shl(x, 2); y.a[0] |= q; A.push_back(y); }
        int n = A.size(); unordered_map<V, int, H> id; id.reserve(2 * n); for (int i = 0; i < n; i++) id[A[i]] = i;
        vector<vector<int>> g(n), b(n);
        for (int i = 0; i < n; i++) {   // 右に壁の17マス、左に3マスを付けて7段進める
            V e = A[i]; for (int j = 0; j < 17; j++) if (0x7501 >> j & 1) e.a[(w + j) / 64] |= 1ULL << ((w + j) % 64);
            e = shl(e, 3); set<int> s;
            for (int q : {0, 2, 3, 6, 7}) {
                if (q >= 6 && !(A[i].a[0] & 1)) continue;
                V f = e; f.a[0] |= q; f = step7(f);
                for (int j = 0; j < L; j++) { int lo = 64 * j; if (lo >= w) f.a[j] = 0; else if (w - lo < 64) f.a[j] &= (1ULL << (w - lo)) - 1; }
                auto it = id.find(f); if (it != id.end()) s.insert(it->second);
            }
            for (int t : s) { g[i].push_back(t); b[t].push_back(i); }
        }
        // 行き来できる窓どうしのかたまり(強連結成分)
        vector<int> ord, comp(n, -1); vector<char> seen(n);
        for (int s = 0; s < n; s++) if (!seen[s]) {
            vector<pair<int, int>> st = {{s, 0}}; seen[s] = 1;
            while (!st.empty()) { int x = st.back().first; if (st.back().second < (int)g[x].size()) { int y = g[x][st.back().second++]; if (!seen[y]) { seen[y] = 1; st.push_back({y, 0}); } } else { ord.push_back(x); st.pop_back(); } }
        }
        int nc = 0; vector<int> size;
        for (int o = n - 1; o >= 0; o--) { int s = ord[o]; if (comp[s] >= 0) continue; vector<int> q = {s}; comp[s] = nc; int c = 0; while (!q.empty()) { int x = q.back(); q.pop_back(); c++; for (int y : b[x]) if (comp[y] < 0) { comp[y] = nc; q.push_back(y); } } size.push_back(c); nc++; }
        vector<char> keep(n), self(n); for (int x = 0; x < n; x++) for (int t : g[x]) if (t == x) self[x] = 1;
        int best = k + 1; bool full = w < 120 || w % 8 == 0;
        if (!full) { for (int x = 0; x < n; x++) keep[x] = size[comp[x]] > 1 || self[x]; }
        else {
            vector<int> df(n, -1), db(n, -1);
            for (int x = 0; x < n; x++) {   // x が番号のいちばん小さい窓になる閉路だけを見る
                vector<int> F = {x}, B = {x}; df[x] = db[x] = 0;
                for (size_t h = 0; h < F.size(); h++) { int y = F[h]; if (df[y] >= k) break; for (int t : g[y]) if (t > x && comp[t] == comp[x] && df[t] < 0) { df[t] = df[y] + 1; F.push_back(t); } }
                if (self[x]) { keep[x] = 1; best = 1; }
                for (size_t h = 0; h < B.size(); h++) { int y = B[h]; if (db[y] >= k) break; for (int t : b[y]) if (t > x && comp[t] == comp[x] && db[t] < 0 && df[t] >= 0) { db[t] = db[y] + 1; B.push_back(t); } }
                for (int y : B) if (y != x && df[y] + db[y] <= k) { keep[y] = keep[x] = 1; best = min(best, df[y] + db[y]); }
                for (int y : F) df[y] = -1;
                for (int y : B) db[y] = -1;
            }
        }
        S.clear(); for (int i = 0; i < n; i++) if (keep[i]) S.push_back(A[i]);
        printf("%d,%d,%zu,%s\n", w, n, S.size(), S.empty() ? "none" : full ? to_string(best).c_str() : "-"); fflush(stdout);
        if (S.empty()) break;
        if (w == last && ac > 3) {      // 残った窓の右端200マス(壁に近い側)を、重なりを除いて書き出す
            set<string> R; for (auto& x : S) { string t; for (int i = w - 200; i < w; i++) t += x.a[i / 64] >> (i % 64) & 1 ? '#' : '.'; R.insert(t); }
            ofstream f(av[3]); for (auto& t : R) f << t << "\n";
        }
    }
}
