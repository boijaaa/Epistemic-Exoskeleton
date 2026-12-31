// 黒1マスから始めた模様の1行の中で、静かでない並びが、続けて何回くり返されるかを数える。どの規則でもよい。
//   g++ -O3 -march=native -fopenmp -std=c++17 -o repeats repeats.cpp
//   ./repeats 0 255 2048 12      規則0〜255を2,048段まで、1組12マスまで
//
// 静かな並び: その並びだけを限りなくくり返した行を動かすと、いつか同じ行に戻るもの。
// 行は、広がりの中 [-t, t] だけを見る。1マスずつ調べる、いちばん素直な書き方。
// 出力の at1〜at4 は、段数の1/8、1/4、1/2、全部までの、いちばん多いくり返しの回数(端数は切り捨て)。
#include <bits/stdc++.h>
using namespace std;

int turn(int rule, int word, int m) {                      // m マスの輪を1段動かす。下のビットほど左
    int next = 0;
    for (int i = 0; i < m; i++) {
        int l = word >> ((i + m - 1) % m) & 1, c = word >> i & 1, r = word >> ((i + 1) % m) & 1;
        next |= (rule >> (4 * l + 2 * c + r) & 1) << i;
    }
    return next;
}
vector<char> quiet_words(int rule, int m) {                // 動かすと、いつか自分に戻るもの
    vector<char> in(1 << m, 1);
    for (size_t size = in.size();;) {
        vector<char> out(1 << m, 0); size_t n = 0;
        for (int w = 0; w < 1 << m; w++) if (in[w]) { char& q = out[turn(rule, w, m)]; n += !q; q = 1; }
        in.swap(out);
        if (n == size) return in;
        size = n;
    }
}
bool shorter(int w, int m) {                               // もっと短い並びのくり返しか
    for (int d = 1; d < m; d++) if (m % d == 0) {
        bool same = true;
        for (int i = 0; i + d < m; i++) same &= (w >> i & 1) == (w >> (i + d) & 1);
        if (same) return true;
    }
    return false;
}

int main(int ac, char** av) {
    if (ac != 5) { fprintf(stderr, "使い方は、始めの説明を見てください\n"); return 1; }
    const int from = atoi(av[1]), to = atoi(av[2]), T = atoi(av[3]), M = atoi(av[4]);
    vector<string> lines(to - from + 1);
    #pragma omp parallel for schedule(dynamic, 1)
    for (int rule = from; rule <= to; rule++) {
        vector<vector<char>> quiet(M + 1);
        for (int m = 1; m <= M; m++) quiet[m] = quiet_words(rule, m);
        const int C = T + M + 2;                           // 原点の場所
        vector<unsigned char> row(2 * C + 1, 0), next(2 * C + 1);
        row[C] = 1;
        int best = 0, length = 0, step = 0, place = 0, at[4] = {0, 0, 0, 0}; string word = "-";
        for (int t = 0; t <= T; t++) {
            const int a = C - t, b = C + t;                // 広がりの両端
            for (int m = 1; m <= M && 2 * m <= 2 * t + 1; m++)
                for (int x = a; x + m <= b;) {
                    int y = x;
                    while (y + m <= b && row[y] == row[y + m]) y++;
                    const int len = y - x + m;             // x から len マスは、m マスごとに同じ
                    if (len >= 2 * m && len / m > best) {
                        int w = 0; for (int i = 0; i < m; i++) w |= row[x + i] << i;
                        if (!shorter(w, m) && !quiet[m][w]) {
                            best = len / m; length = len; step = t; place = x - C;
                            word.clear(); for (int i = 0; i < m; i++) word += row[x + i] ? '#' : '.';
                        }
                    }
                    x = y + 1;
                }
            for (int i = 0; i < 4; i++) if (t == T >> (3 - i)) at[i] = best;
            const int back = row[0];                       // 広がりの外は、いつも1色
            next[0] = next[2 * C] = rule >> (back * 7) & 1;
            for (int x = 1; x < 2 * C; x++) next[x] = rule >> (4 * row[x - 1] + 2 * row[x] + row[x + 1]) & 1;
            row.swap(next);
        }
        char s[200]; snprintf(s, 200, "%d,%d,%d,%d,%d,%s,%d,%d,%d", rule, at[0], at[1], at[2], at[3], word.c_str(), length, step, place);
        lines[rule - from] = s;
    }
    puts("rule,at1,at2,at3,at4,word,length,step,place");
    for (auto& s : lines) puts(s.c_str());
}
