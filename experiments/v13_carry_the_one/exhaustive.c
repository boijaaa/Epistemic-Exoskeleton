/* 2進の足し算の例題を、桁数ごとに全部調べる。

   学ぶ人は「右端の桁から同じ規則で1桁ずつ進み、次の桁へ渡す記憶は1ビット(始めは0)」と知っている。
   次に渡す記憶の決め方(表)は 2^8 = 256 通り。その全部を同時に動かし、例題と食い違ったものを落とす。
   README の条件(場面が全部出る、組が1つにつながる)は使わない。

   途中式つき    : 記憶・上の数字・下の数字の8通りが、全部出てくる例題の数
   答えだけ      : 最後まで残る表が、足し算の1つだけになる例題の数
   向きも知らない: そのうち、左から読む筆算では1つも答えが合わない例題の数

   cc -O2 -o exhaustive exhaustive.c && ./exhaustive        8〜12桁(数秒)
   ./exhaustive 13                                          13桁まで(10秒ほど)
*/
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint64_t w[4]; } set;            /* 256通りの表の集まり */
typedef struct { set alive, state, saw[2][2][4]; } run; /* saw[答え][記憶][組]: そこでその答えを書いたことがある表 */

static set next1[2][4];                            /* next1[記憶][組]: 次の記憶が1になる表 */
static int digits, pair[16], out[16];
static uint64_t working, answer, any;

static void step(run *r, int p, int o) {
    for (int k = 0; k < 4; k++) {
        uint64_t in[2] = { r->alive.w[k] & ~r->state.w[k], r->alive.w[k] & r->state.w[k] };
        uint64_t to = 0, bad = 0;
        for (int s = 0; s < 2; s++) {
            bad |= in[s] & r->saw[1 - o][s][p].w[k];  /* 同じ場面で違う答えは書けない */
            r->saw[o][s][p].w[k] |= in[s];
            to |= in[s] & next1[s][p].w[k];
        }
        r->alive.w[k] &= ~bad;
        r->state.w[k] = to;
    }
}

static int count(const set *a) {
    int c = 0;
    for (int k = 0; k < 4; k++) c += __builtin_popcountll(a->w[k]);
    return c;
}

static void start(run *r) {
    memset(r, 0, sizeof *r);
    memset(&r->alive, 0xff, sizeof r->alive);
}

static void walk(const run *r, int i, int carry, unsigned seen) {
    if (i == digits) {
        working += seen == 255;
        if (count(&r->alive) == 1) {
            answer++;
            run left;
            start(&left);
            for (int k = digits - 1; k >= 0; k--) step(&left, pair[k], out[k]);
            any += count(&left.alive) == 0;
        }
        return;
    }
    for (int p = 0; p < 4; p++) {
        int sum = (p >> 1) + (p & 1) + carry;
        run next = *r;
        pair[i] = p;
        out[i] = sum & 1;
        step(&next, p, sum & 1);
        walk(&next, i + 1, sum >> 1, seen | 1u << (2 * p + carry));
    }
}

int main(int argc, char **argv) {
    int last = argc > 1 ? atoi(argv[1]) : 12;
    if (last < 8 || last > 15) { fprintf(stderr, "桁数は8〜15\n"); return 1; }
    for (int d = 0; d < 256; d++)
        for (int s = 0; s < 2; s++)
            for (int p = 0; p < 4; p++)
                if (d >> (2 * p + s) & 1) next1[s][p].w[d / 64] |= 1ull << (d % 64);
    puts("digits,problems,with_working,answer_only,answer_only_any_direction");
    for (digits = 8; digits <= last; digits++) {
        run r;
        start(&r);
        working = answer = any = 0;
        walk(&r, 0, 0, 0);
        printf("%d,%llu,%llu,%llu,%llu\n", digits, 1ull << (2 * digits), (unsigned long long)working,
               (unsigned long long)answer, (unsigned long long)any);
        fflush(stdout);
    }
    return 0;
}
