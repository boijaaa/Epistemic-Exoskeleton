// 規則73を「時計の列」の形で長く動かし、壁ぎわ64個の時計が、前に出た並びに戻るかを見る。
//   g++ -O3 -march=native -std=c++17 -o long_run long_run.cpp
//   ./long_run 50000000 | diff - results/long_run.csv      (40分ほど。メモリは250MBほど)
//   ./long_run 1000000      (数秒。最後の行のほかは、表の始めの部分と同じになる)
//
// 左右は対称なので、右半分だけを計算する。時計1個を2ビットで持つ。
//   now: いま鳴っている    two: あと2段で鳴る    どちらでもなければ、次の段で鳴る
// 壁は7段で時計2個ぶん外へ動く。段 7k+3 に、壁ぎわの時計 2k-64 〜 2k-1 が鳴っているかどうかを書きとめる。
//   表の clocks  : それを16進数で書いたもの。鳴っていれば1。いちばん大きい桁が壁の側
//   表の repeats : そこまでの記録(k は32以上)のうち、前に出た並びと同じだったものの数
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u;

const long BLOCK = 126;            // まとめて進める段数。7の倍数
const long TILE = 1024;            // 一度に進める幅。64個の時計を1語とする

// 壁の外側では、時計 2m と 2m+1 が、段を3で割った余りが m の余りと同じ段に鳴る
bool outside(long clock, long t) { return (t - clock / 2) % 3 == 0; }
u outside_word(long w, long t) { u x = 0; for (int i = 0; i < 64; i++) if (outside(64 * w + i, t)) x |= 1ULL << i; return x; }

// 語 lo から hi の手前までを1段進める。答えは1語左へずらして書く。読み終わった所に書くので、配列は1組でよい
void advance_words(u* now, u* two, long lo, long hi) {
    if (lo == 0 && hi > 0) {       // まん中。時計 -1 は時計 1 と同じ
        u q = now[0], l = q << 1 | (q >> 1 & 1), r = q >> 1 | now[1] << 63, d = two[0];
        now[-1] = ~(q | d);
        two[-1] = q & (l ^ r);
        lo = 1;
    }
    #pragma GCC ivdep
    for (long x = lo; x < hi; x++) {
        u q = now[x], l = q << 1 | now[x - 1] >> 63, r = q >> 1 | now[x + 1] << 63, d = two[x];
        now[x - 1] = ~(q | d);
        two[x - 1] = q & (l ^ r);  // 片どなりだけが同時に鳴ったら、次は3段後
    }
}

void print_table(const vector<u>& record) {
    long K = record.size() - 1, repeats = 0;
    vector<pair<u, long>> order;                           // 同じ並びを、早い順にとなりへ集める
    order.reserve(K + 1);
    for (long k = 32; k <= K; k++) order.push_back({record[k], k});
    sort(order.begin(), order.end());
    vector<char> again(K + 1, 0);
    for (size_t i = 1; i < order.size(); i++) if (order[i].first == order[i - 1].first) again[order[i].second] = 1;
    puts("moves,step,clocks,repeats");
    for (long k = 0; k <= K; k++) {
        repeats += again[k];
        long every = k < 10000 ? 1000 : k < 100000 ? 10000 : 100000;
        if (k == K || (k && k % every == 0)) printf("%ld,%ld,%016llx,%ld\n", k, 7 * k + 3, record[k], repeats);
    }
}

int main(int ac, char** av) {
    long last = ac > 1 ? atol(av[1]) : 1000000;
    vector<u> record;              // k 番目が、段 7k+3 の壁ぎわ64個

    // はじめの423段は、時計1個ずつ、規則のとおりに進める。まん中の時計だけ段1に、ほかは段0に鳴る
    const long START = 423;
    vector<int> wait(1024, 0), next(1024);
    wait[0] = 1;
    long t = 0;
    for (; t < START; t++) {
        if (t % 7 == 3) {
            long k = t / 7; u x = 0;
            for (int i = 0; i < 64; i++) if (wait[labs(2 * k - 64 + i)] == 0) x |= 1ULL << i;
            record.push_back(x);
        }
        for (int i = 0; i < 1023; i++) next[i] = wait[i] ? wait[i] - 1 : (wait[i ? i - 1 : 1] == 0) == (wait[i + 1] == 0) ? 1 : 2;
        next[1023] = next[1021];   // 遠くの時計は、どれも同じ動きをしている
        wait.swap(next);
    }

    // ここから先は64個ずつ。右の外側には、壁の外の形がどこまでも続いているとしてよい。
    // 壁の外はその形のまま変わらず、内側に効くのは壁のすぐ外側だけだからである
    auto words = [](long s) { return (2 * s / 7 + 140) / 64 + 2; };
    long margin = 4 * BLOCK + 32, n = words(t + BLOCK);    // 左へずらして書くための余白
    vector<u> a(words(last + BLOCK) + margin + 64, 0), b(a.size(), 0);
    u *now = a.data() + margin, *two = b.data() + margin;
    for (long i = 0; i < 64 * n; i++) {
        bool in = i < 2 * (t / 7) + 40;
        if (in ? wait[i] == 0 : outside(i, t)) now[i / 64] |= 1ULL << (i % 64);
        if (in ? wait[i] == 2 : outside(i, t + 2)) two[i / 64] |= 1ULL << (i % 64);
    }
    for (; t < last; t += BLOCK) {
        // 壁ぎわの12語だけを別に進めて、壁が動くたびに64個を書きとめる
        long k = t / 7, w = max(0L, (2 * k - 64 - BLOCK - 8) >> 6);
        const int M = 12;
        u p[M], q[M], p2[M], q2[M];
        for (int i = 0; i < M; i++) { p[i] = w + i < n ? now[w + i] : outside_word(w + i, t); q[i] = w + i < n ? two[w + i] : outside_word(w + i, t + 2); }
        for (int s = 0; s < BLOCK; s++) {
            if (s % 7 == 0) {
                long at = 2 * (k + s / 7) - 64 - 64 * w; int i = at >> 6, o = at & 63;
                record.push_back(o ? p[i] >> o | p[i + 1] << (64 - o) : p[i]);
            }
            for (int i = 0; i < M; i++) {
                u l = p[i] << 1 | (i ? p[i - 1] >> 63 : w ? 0 : p[0] >> 1 & 1), r = p[i] >> 1 | (i + 1 < M ? p[i + 1] << 63 : 0);
                q2[i] = p[i] & (l ^ r); p2[i] = ~(p[i] | q[i]);
            }
            memcpy(p, p2, sizeof p); memcpy(q, q2, sizeof q);
        }
        // 全体を BLOCK 段進める。左から順に、少しずつ左へずらしながら進めると、メモリの行き来が少ない
        for (long i = n; i < words(t + BLOCK); i++) { now[i] = outside_word(i, t); two[i] = outside_word(i, t + 2); }
        n = words(t + BLOCK);
        for (long from = 0;; from += TILE) {
            bool end = from + TILE >= n + BLOCK;
            for (long s = 0; s < BLOCK; s++) {
                long lo = max(0L, from - s), hi = end ? n : min(n, from + TILE - s);
                if (hi == n) now[n - s] = outside_word(n, t + s);
                if (lo < hi) advance_words(now - s, two - s, lo, hi);
            }
            if (end) break;
        }
        memmove(now, now - BLOCK, 8 * (n + 1));
        memmove(two, two - BLOCK, 8 * (n + 1));
    }

    print_table(record);
    if (ac > 2) { FILE* f = fopen(av[2], "wb"); fwrite(record.data(), 8, record.size(), f); fclose(f); }   // 全部の記録がほしいとき
}
