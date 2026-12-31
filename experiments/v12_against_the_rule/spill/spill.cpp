// 規則73の中心から右へ渡る同時発火を数える。
//   g++ -O3 -march=native -std=c++17 -o spill spill.cpp
//   ./spill 段数        段数までに出たものを数える（表は標準出力）
// 時計 i は位置 2i。待ち時間 0 を F、1 を O のビットで持つ。左右対称なので右半分だけを動かす。
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef uint64_t u64;
int main(int argc, char** argv) {
  if (argc != 2) return 1;
  const long S = atol(argv[1]), T = S + 300;
  const long M = T / 128 + 16;
  std::vector<u64> a(M + 2), b(M + 2), c(M + 2);
  u64 *F = &a[1], *O = &b[1], *G = &c[1];
  std::vector<u64> f0(T + 1), o0(T + 1);          // 時計0〜63の記録
  long have = 0;                                   // ここまでの語が入っている
  auto grow = [&](long n, long t) {                // 広がりの外は全部同じ待ち時間
    for (; have < n; have++) F[have] = t & 1 ? 0 : ~0ull, O[have] = t & 1 ? ~0ull : 0;
  };
  grow(4, 0);
  F[0] &= ~1ull; O[0] |= 1;                        // 時刻0は中心だけ黒
  for (long t = 0; t <= T; t++) {
    f0[t] = F[0]; o0[t] = O[0];
    grow(t / 128 + 4, t);
    const long w = std::min(have - 1, (T - t) / 128 + 4);  // これより外は中心に間に合わない
    F[-1] = (F[0] >> 1 & 1) << 63;                 // 時計 -1 は時計 1 の鏡
    u64* __restrict g = G; const u64* __restrict p = F; const u64* __restrict o = O;
    for (long i = 0; i < w; i++) {
      const u64 L = p[i] << 1 | p[i - 1] >> 63, R = p[i] >> 1 | p[i + 1] << 63;
      g[i] = ~(o[i] | (p[i] & (L ^ R)));
    }
    u64* old = F; F = O; O = G; G = old;
    if (w == have - 1) have = w;                   // 端の語は次に作り直す
  }
  auto f = [&](long t, int i) { return f0[t] >> i & 1; };
  auto o = [&](long t, int i) { return o0[t] >> i & 1; };
  std::vector<long> count(40), first(40, -1), ready(40), quiet(40);
  long over2 = 0, differ = 0, odd2 = 0;
  for (long t = 1; t <= S; t++) {
    if (!(f(t, 0) && f(t, 1))) continue;
    int n = 0;
    for (;; n++) {
      if (n > 38) { puts("too long"); return 1; }
      count[n]++; if (first[n] < 0) first[n] = t;
      const bool r = o(t + 3 * n, n + 2), q = !f(t + 3 * n + 1, n + 3);
      ready[n] += r; quiet[n] += q;
      const bool next = f(t + 3 * n + 3, n + 1) && f(t + 3 * n + 3, n + 2);
      if (next != (r && q)) { puts("rule broken"); return 1; }
      if (!next) break;
    }
    if (n < 2) continue;
    int k = 0;                                     // 2回渡った時の、前方の交互の長さ
    while (k % 2 ? f(t + 6, 4 + k) : o(t + 6, 4 + k)) k++;
    over2++; differ += n != 2 + k / 2;
    odd2 += k % 2 && !f(t + 6, 4 + k) && !o(t + 6, 4 + k);
  }
  puts("passes,count,first,ready,quiet");
  for (int n = 0; count[n]; n++) printf("%d,%ld,%ld,%ld,%ld\n", n, count[n], first[n], ready[n], quiet[n]);
  printf("twice,%ld,,,\ndiffer,%ld,,,\nodd_then_two,%ld,,,\n", over2, differ, odd2);
}
