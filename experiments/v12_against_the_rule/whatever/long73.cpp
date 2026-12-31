// 規則73だけを、64マスずつまとめて遠くまで動かし、静かでない並びがどこまで長く続くかを、1組の長さごとに記録する。
//   g++ -O3 -march=native -fopenmp -std=c++17 -o long73 long73.cpp
//   ./long73 6400000            出力の at1〜at5 は、段数の1/256、1/64、1/16、1/4、全部までの、いちばん長い列のマスの数
//
// 左右対称なので、右半分と、真ん中の左192マスだけを持つ。壁(真ん中から 4t/7 マス)の少し外までを見る。その外は、
// 3段ごとに同じ形に戻る12マスごとの並びで、静かである(../wall73.lean)。
// 1組が奇数マスの並びは、全部白か全部黒のほかには続かない。4マスと8マスは、どこまで見ても2回ほどしか続かないので、
// repeats.cpp で数える。ここでは残りの6通りを調べる。
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef uint64_t W;

const int LEFT = 192;                                      // x = 0 のビットの場所
const W LOW16 = 0x0001000100010001ULL, HIGH16 = LOW16 << 15, LOW8 = 0x0101010101010101ULL, HIGH8 = LOW8 << 7;

inline W flip(W x) {                                       // ビットの左右を入れかえる
    x = __builtin_bswap64(x);
    x = (x >> 4 & 0x0F0F0F0F0F0F0F0FULL) | (x & 0x0F0F0F0F0F0F0F0FULL) << 4;
    x = (x >> 2 & 0x3333333333333333ULL) | (x & 0x3333333333333333ULL) << 2;
    return (x >> 1 & 0x5555555555555555ULL) | (x & 0x5555555555555555ULL) << 1;
}
int ring(int w, int m) {                                   // m マスの輪を1段動かす
    int full = (1 << m) - 1, l = (w << 1 | w >> (m - 1)) & full, r = (w >> 1 | w << (m - 1)) & full;
    return (~(l | w | r) | (w & (l ^ r))) & full;
}
struct Unit {
    int m; vector<char> skip;                              // skip: 静かな並びと、もっと短い並びのくり返し
    long best = 0, at[5] = {0, 0, 0, 0, 0}, step = 0, place = 0; string word = "-";
    explicit Unit(int size) : m(size), skip(1 << size, 1) {
        for (size_t n = skip.size();;) {
            vector<char> out(1 << m, 0); size_t k = 0;
            for (int w = 0; w < 1 << m; w++) if (skip[w]) { char& q = out[ring(w, m)]; k += !q; q = 1; }
            skip.swap(out);
            if (k == n) break;
            n = k;
        }
        for (int d = 1; d < m; d++) if (m % d == 0) for (int w = 0; w < 1 << m; w++) if ((w >> d | w << (m - d)) % (1 << m) == w) skip[w] = 1;
    }
};

struct Rows {
    vector<W> row, next;
    explicit Rows(long T) : row((T + LEFT) / 64 + 8, 0), next(row.size()) { row[LEFT / 64] = 1; }
    void turn(long t) {                                    // 段 t から t+1 へ
        const long n = (t + LEFT) / 64 + 3;
        const W* a = row.data(); W* b = next.data();
        b[0] = 0;
        #pragma GCC ivdep
        for (long i = 1; i < n; i++) {
            W l = a[i] << 1 | a[i - 1] >> 63, r = a[i] >> 1 | a[i + 1] << 63;
            b[i] = ~(l | a[i] | r) | (a[i] & (l ^ r));
        }
        for (int k = 0; k < 3; k++) b[2 - k] = flip(b[3 + k] >> 1 | b[4 + k] << 63);   // 真ん中の左は、右の裏返し
        for (long i = n; i < min<long>(n + 3, row.size()); i++) b[i] = t & 1 ? 0 : ~(W)0;   // 広がりの外は1色
        row.swap(next);
    }
};

void look(const W* a, long limit, long t, Unit& u) {       // この段に、今までより長い列があれば記録する
    const int m = u.m; const long words = limit / 64;
    auto differ = [&](long i) { return a[i] ^ (a[i] >> m | a[i + 1] << (64 - m)); };   // m マス先とちがう所
    const long need = u.best - m + 1;                      // これだけ続けて同じなら、記録がのびる
    const int kind = need >= 47 ? 2 : need >= 31 ? 1 : 0;
    long last = -1;
    for (long s = 0; s < words; s += 64) {
        const long e = min(words, s + 64);
        W hit = 0;
        if (kind == 0) for (long i = s; i < e; i++) { W d = differ(i); hit |= (d - LOW8) & ~d & HIGH8; }
        else if (kind == 1) for (long i = s; i < e; i++) { W d = differ(i); hit |= (d - LOW16) & ~d & HIGH16; }
        else for (long i = s; i < e; i++) { W d = differ(i), f = a[i + 1] ^ (a[i + 1] >> m | a[i + 2] << (64 - m)); f = d >> 16 | f << 48; hit |= (d - LOW16) & ~d & (f - LOW16) & ~f & HIGH16; }
        if (!hit) continue;
        for (long i = s; i < e; i++) {
            W d = differ(i);
            for (int k = 0; k < 64; k += 8) if ((d >> k & 255) == 0) {
                const long b = 64 * i + k;
                if (b < last) continue;                    // もう調べた列の中
                long x = b, y = b;
                for (;;) { if (x % 64 == 0) { if (x == 0) break; W q = differ(x / 64 - 1); if (!q) { x -= 64; continue; } x -= __builtin_clzll(q); break; }
                           W q = differ(x / 64) << (64 - x % 64); if (!q) { x -= x % 64; continue; } x -= __builtin_clzll(q); break; }
                while (y < limit) { W q = differ(y / 64) >> (y % 64); if (!q) { y += 64 - y % 64; continue; } y += __builtin_ctzll(q); break; }
                last = y;
                if (y - x + m <= u.best) continue;
                int w = 0; for (int j = 0; j < m; j++) w |= (a[(x + j) / 64] >> ((x + j) % 64) & 1) << j;
                if (u.skip[w]) continue;
                u.best = y - x + m; u.step = t; u.place = x - LEFT;
                u.word.clear(); for (int j = 0; j < m; j++) u.word += w >> j & 1 ? '#' : '.';
            }
        }
    }
}

int main(int ac, char** av) {
    if (ac != 2) { fprintf(stderr, "使い方は、始めの説明を見てください\n"); return 1; }
    const long T = atol(av[1]);
    vector<Unit> units; for (int m : {2, 6, 10, 12, 14, 16}) units.emplace_back(m);
    const int teams = min<int>(omp_get_max_threads(), units.size());
    #pragma omp parallel for schedule(static, 1)
    for (int g = 0; g < teams; g++) {                      // 手分けして、それぞれが同じ模様を動かす
        Rows rows(T);
        for (long t = 0; t <= T; t++) {
            const long limit = LEFT + 4 * t / 7 + 64;
            for (size_t k = g; k < units.size(); k += teams) {
                if (t > 100) look(rows.row.data(), min(limit, (long)(rows.row.size() - 4) * 64), t, units[k]);
                for (int j = 0; j < 5; j++) if (t == T >> (2 * (4 - j))) units[k].at[j] = units[k].best;
            }
            rows.turn(t);
        }
    }
    puts("unit,at1,at2,at3,at4,at5,word,step,place");
    for (auto& u : units) printf("%d,%ld,%ld,%ld,%ld,%ld,%s,%ld,%ld\n", u.m, u.at[0], u.at[1], u.at[2], u.at[3], u.at[4], u.word.c_str(), u.step, u.place);
}
