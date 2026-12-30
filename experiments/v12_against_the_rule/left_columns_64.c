/* 規則 30 の左の列が、2,107,985,255 列目より手前では 64 段のくり返しにならないことを調べる。

   cc -O2 -o left_columns_64 left_columns_64.c && ./left_columns_64        20 秒ほど

   左の列 j は、段 t のマス -t+j。L_j(t+1) = L_{j-2}(t) xor (L_{j-1}(t) or L_j(t))。
   1. 始めの 88,064 列を、黒 1 マスから 240,000 段計算する。32 段前と全部同じになったことを確かめる
      (この 88,064 列だけで次が決まるので、そこから先はずっと 32 段ごとのくり返し)。
   2. 落ち着いた 2 列が分かれば、次の列は、左どなりに黒がある限り 1 通りに決まる。32 段ぶんを 32 ビットで持って先へたどる。
   3. 真っ白な列に着いたら、その左の列の黒の数が奇数なら、次の列で 64 段になる。
      偶数なら 32 段のままで、次の列は 2 通りある。どちらが本物の模様かは調べず、両方をたどる。
   だから、出てくる列の番号は「どちらに進んでも、これより手前では 64 段にならない」という下の限り。
   ちょうどこの列で 64 段になることは、Cappallo(2026)が確かめている。 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define WORDS 1376
#define COLS (WORDS * 64)
#define STEPS 240000
#define LIMIT 2200000000ULL

static uint32_t rot(uint32_t x, int k) { return x << k | x >> (32 - k); }

/* h(t+1) = f(t) xor (g(t) or h(t)) を満たす、32 段ごとにくり返す h。g には黒があること。 */
static uint32_t next(uint32_t f, uint32_t g) {
    uint32_t G = rot(g, 1), v = rot(f, 1) ^ G, p = ~G;
    for (int k = 1; k < 32; k *= 2) { v ^= p & rot(v, k); p &= rot(p, k); }
    return v;
}

static void step(uint64_t *v) {
    uint64_t c1 = 0, c2 = 0;
    for (int i = 0; i < WORDS; i++) {
        uint64_t x = v[i], one = x << 1 | c1, two = x << 2 | c2;
        c1 = x >> 63; c2 = x >> 62;
        v[i] = two ^ (one | x);
    }
}

int main(void) {
    static uint64_t v[WORDS], old[WORDS];
    static uint32_t col[COLS];
    v[0] = 1;
    for (long t = 0; t < STEPS; t++) step(v);
    memcpy(old, v, sizeof v);
    for (int t = 0; t < 32; t++) {
        for (int j = 0; j < COLS; j++) col[j] |= (uint32_t)(v[j >> 6] >> (j & 63) & 1) << t;
        step(v);
    }
    if (memcmp(old, v, sizeof v)) { puts("まだ落ち着いていない"); return 1; }
    long bad = 0;
    for (int j = 2; j < COLS; j++) if (col[j - 1] && next(col[j - 2], col[j - 1]) != col[j]) bad++;
    printf("始めの %d 列は 32 段ごとのくり返しに落ち着いた。次の列の決め方との食い違い %ld\n", COLS, bad);

    struct { uint32_t f, g; uint64_t j; } todo[64];
    int n = 1;
    uint64_t best = 0;
    todo[0].f = col[COLS - 2]; todo[0].g = col[COLS - 1]; todo[0].j = COLS;
    while (n) {
        n--;
        uint32_t f = todo[n].f, g = todo[n].g, h = 1;
        uint64_t j = todo[n].j;
        for (; j < LIMIT; j++) { h = next(f, g); if (!h) break; f = g; g = h; }
        if (j >= LIMIT) { printf("  %llu 列目まで、真っ白な列はない\n", LIMIT - 1); continue; }
        int black = __builtin_popcount(g);
        printf("  真っ白な列 %llu、その左の列の黒は %d 個 → %s\n", (unsigned long long)j, black,
               black & 1 ? "次の列で 64 段になる" : "32 段のまま、2 通りに分かれる");
        if (black & 1) { if (!best || j + 1 < best) best = j + 1; continue; }
        uint32_t u = 0;
        for (int t = 0; t < 31; t++) u |= ((u >> t ^ g >> t) & 1) << (t + 1);
        for (int b = 0; b < 2; b++) { todo[n].f = 0; todo[n].g = b ? ~u : u; todo[n].j = j + 2; n++; }
    }
    printf("64 段になるのは、早くても %llu 列目\n", (unsigned long long)best);
    return bad || best != 2107985255ULL;
}
