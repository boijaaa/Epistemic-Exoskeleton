"""正四面体から見た、残りの 9 規則。

上の段の左・真ん中・右の 3 マスの白黒(8 通り)を、立方体の 8 つの角と見ると、
黒の数が奇数の 4 つの角と、偶数の 4 つの角が、それぞれ正四面体になる。
そこでだけ黒を出すのが規則 150 と 105。

    python tetrahedron.py           調べて結果を表示する
    python tetrahedron.py --check   同じことを調べ、README に書いた値と合うかを確かめる。
                                    tetrahedron.lean の定義が v0.9 と同じ文かも調べる

調べること
  1. 残りの 9 規則は、正四面体の角を 1 つ辺に沿って隣へずらすか、1 つ削った形。そういう規則は全部で 32
  2. 規則 150 の模様は、シェルピンスキーの四面体の点を数えて、奇数個の所を黒にしたもの(128 段まで)
  3. 正四面体の規則 150 と 105 では、右端から z 列目の斜めの列は、2(z + 1) 段以内にくり返す(44 列まで)。
     40 列目のくり返しを、規則 30、45、75(results/diagonal_periods.csv)と比べる
  4. 規則 73 を 4000 段計算すると、白黒黒白の壁は 1 つもなく、同じ色のかたまりはどれも奇数の長さ。
     真ん中の ±200 マスで、2000〜4000 段のあいだに 1000 段以内のくり返しになる縦の列は、中央の 1 本だけ
  5. 正四面体のままの規則 105 では、3 段目に長さ 2 のかたまりが出る
  6. 黒の背景に白 1 マスを置いて始めた規則 73 は、黒 1 マスから始めた規則 109 の白黒反転(2000 段まで)。
     規則 109 の行は v0.9 の型(results/rules.csv)のとおりで、v0.11 の縮める見方 27 通りでは表ができない

Python 3.12、標準ライブラリだけ。10 秒ほど。
"""

import csv
import re
import sys
from pathlib import Path

import search_pictures
from diagonal_periods import V09, definitions

HERE = Path(__file__).resolve().parent
LEANT = HERE / "tetrahedron.lean"
TABLE = HERE / "results" / "diagonal_periods.csv"
ODD = (1, 2, 4, 7)    # □□■ □■□ ■□□ ■■■   黒の数が奇数(規則 150)
EVEN = (0, 3, 5, 6)   # □□□ □■■ ■□■ ■■□   黒の数が偶数(規則 105)
REST = (30, 86, 135, 149, 45, 101, 75, 89, 73)


def rule(R, l, c, r):
    return (R >> (4 * l + 2 * c + r)) & 1


def icon(k):
    return "".join("■" if (k >> i) & 1 else "□" for i in (2, 1, 0))


def run(R, T, white=False):
    """黒 1 マスから T 段(white なら、黒の背景に白 1 マス)。各段を 1 つの整数のビットで持つ。
    ビット i はマス x = i - (T + 1)。"""
    W = 2 * T + 3
    mask = (1 << W) - 1
    row, b = 1 << (T + 1), 0
    if white:
        row, b = mask ^ row, 1
    rows = [row]
    for _ in range(T):
        L = ((row << 1) & mask) | b          # 左上のマス
        Rr = (row >> 1) | (b << (W - 1))     # 右上のマス
        new = 0
        for k in range(8):
            if (R >> k) & 1:
                l, c, r = (k >> 2) & 1, (k >> 1) & 1, k & 1
                new |= (L if l else L ^ mask) & (row if c else row ^ mask) & (Rr if r else Rr ^ mask)
        row, b = new, rule(R, b, b, b)
        rows.append(row)
    return rows, W


def as_text(row, W):
    """左から右へ、マスの色を '0' と '1' で並べる。"""
    return format(row, f"0{W}b")[::-1]


def inner_runs(s):
    """両端の背景につながるかたまりを除いた、かたまりの長さ。"""
    lengths = [m.end() - m.start() for m in re.finditer(r"0+|1+", s)]
    return lengths[1:-1]


def near_tetrahedron():
    slid, cut = set(), set()
    for T in (ODD, EVEN):
        base = sum(1 << k for k in T)
        for v in T:
            cut.add(base & ~(1 << v))
            for i in range(3):
                slid.add((base & ~(1 << v)) | (1 << (v ^ (1 << i))))
    return slid, cut


def describe(R):
    V = {k for k in range(8) if (R >> k) & 1}
    for T, name in ((set(ODD), 150), (set(EVEN), 105)):
        gone, extra = sorted(T - V), sorted(V - T)
        if len(gone) == 1 and len(extra) == 1:
            side = {4: "左", 1: "右", 2: "真ん中"}[gone[0] ^ extra[0]]
            return f"規則{name}の {icon(gone[0])} を {icon(extra[0])} へずらす({side}のマスだけ違う角へ)"
        if len(gone) == 1 and not extra:
            return f"規則{name}の {icon(gone[0])} を削る"
    return None


def diagonal_period(rows, W, T, z):
    seq = "".join(str((rows[t] >> (t - z + T + 1)) & 1) for t in range(len(rows)))
    for P in range(1, len(seq) // 2):
        if seq[P:] == seq[:-P]:
            return P
    return None


def report():
    ok = True

    def claim(text, good):
        nonlocal ok
        ok &= good
        print(("一致　" if good else "不一致　") + text)

    if "--check" in sys.argv:
        same = definitions(LEANT, ("rule", "cell")) == definitions(V09, ("rule", "cell"))
        claim("tetrahedron.lean の rule と cell は v0.9 と同じ文", same and None not in definitions(LEANT, ("rule", "cell")))

    # 1. 正四面体の角を動かした形
    print("\n1. 残りの 9 規則")
    for R in REST:
        print(f"   規則{R:3d}  {describe(R)}")
    slid, cut = near_tetrahedron()
    others = sorted((slid | cut) - set(REST))
    claim(f"ずらした形 {len(slid)}、削った形 {len(cut)}、合わせて {len(slid | cut)}。残りの 9 規則はすべてこの中",
          len(slid) == 24 and len(cut) == 8 and set(REST) <= slid | cut and all(describe(R) for R in REST))
    print(f"   ほかの {len(others)} 規則(解けている): {others}")

    # 2. 規則 150 とシェルピンスキーの四面体
    T = 128
    rows, W = run(150, T)
    bad = 0
    for t in range(T + 1):
        count = {}
        for a in range(t + 1):
            for c in range(t + 1 - a):
                b = t - a - c
                if a & b == 0 and b & c == 0 and a & c == 0:      # t!/(a!b!c!) が奇数
                    count[c - a] = count.get(c - a, 0) + 1
        for x in range(-T - 1, T + 2):
            bad += (count.get(x, 0) & 1) != (rows[t] >> (x + T + 1)) & 1
    print("\n2. 規則 150")
    claim(f"四面体の点を数えた影と、0〜{T} 段の模様の食い違い {bad}", bad == 0)

    # 3. 斜めの列のくり返し
    print("\n3. 右端から z 列目の斜めの列のくり返し(0〜44 列)")
    T = 300
    p40 = {}
    for R in (150, 105):
        rows, W = run(R, T)
        per = [diagonal_period(rows, W, T, z) for z in range(45)]
        p40[R] = per[40]
        claim(f"規則{R}: どの列も 2(z+1) 段以内　40 列目は {per[40]} 段",
              all(p is not None and p <= 2 * (z + 1) for z, p in enumerate(per)) and per[40] == 64)
    saved = {(int(r["rule"]), int(r["z"])): int(r["period"]) for r in csv.DictReader(TABLE.open())}
    want = {30: 65536, 45: 524288, 75: 524288}
    for R, v in want.items():
        claim(f"規則{R}: 40 列目は {saved[(R, 40)]} 段(results/diagonal_periods.csv)", saved[(R, 40)] == v)

    # 4. 規則 73
    print("\n4. 規則 73 を 4000 段")
    T = 4000
    rows, W = run(73, T)
    walls = even = 0
    texts = []
    for t, row in enumerate(rows):
        s = as_text(row, W)
        walls += s.count("0110")
        even += sum(1 for n in inner_runs(s) if n % 2 == 0)
        if t >= 2000:
            texts.append(s)
    claim(f"白黒黒白の壁 {walls} 個、偶数の長さのかたまり {even} 個", walls == 0 and even == 0)
    repeat = []
    for x in range(-200, 201):
        col = "".join(s[x + T + 1] for s in texts)
        P = next((P for P in range(1, 1001) if col[P:] == col[:-P]), None)
        if P is not None:
            repeat.append((x, P))
    claim(f"真ん中の ±200 マスで、2000〜4000 段に 1000 段以内のくり返しになる列: {repeat}", repeat == [(0, 2)])

    # 5. 規則 105
    print("\n5. 規則 105")
    rows, W = run(105, 20)
    first = next((t, n) for t, row in enumerate(rows) for n in inner_runs(as_text(row, W)) if n % 2 == 0)
    claim(f"最初に偶数の長さのかたまりが出るのは {first[0]} 段目、長さ {first[1]}", first == (3, 2))

    # 6. 白 1 マスから始めた規則 73
    print("\n6. 白 1 マスから始めた規則 73")
    T = 2000
    w73, W = run(73, T, white=True)
    b109, _ = run(109, T)
    mask = (1 << W) - 1
    claim("黒の背景に白 1 マスの規則 73 は、黒 1 マスの規則 109 の白黒反転(0〜2000 段)",
          all(a == b ^ mask for a, b in zip(w73, b109)))
    v09 = next(r for r in csv.DictReader((V09.parent / "results" / "rules.csv").open()) if r["rule"] == "109")
    period, start = int(v09["period"]), int(v09["start"])

    def expand(n):
        return "".join(tok[1:-3] * n if tok.endswith(")^s") else tok for tok in v09["pattern"].split())

    match = all(as_text(b109[t], W)[T + 1 - t:T + 2 + t] == expand((t - start) // period)
                for t in range(start, T + 1, period))
    claim(f"規則 109 の {start}+{period}s 段目の行は、v0.9 の型のとおり(2000 段まで)", match)
    pic = search_pictures.Picture(109)
    found = [view for view in search_pictures.VIEWS if search_pictures.zoom(pic, view)[0] is not None]
    claim(f"規則 109 は、縮める見方 27 通りのどれでも表ができない(できた見方 {found})", found == [])

    print("\n" + ("すべて一致" if ok else "不一致あり"))
    return ok


if __name__ == "__main__":
    sys.exit(0 if report() else 1)
