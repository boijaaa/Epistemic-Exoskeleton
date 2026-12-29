"""規則 30、45、75 の、右端から z 列目の斜めの列が、何段ごとにくり返すかを測る。

斜めの列 b_z(t) は、段 t の、右端から z マス左のマス(マス t - z)の色。
3 つの規則では、次の色が「左のマス」と「中と右から決まる値」の排他的論理和になるので、
    b_z(t + 1) = b_z(t) xor g(b_{z-1}(t), b_{z-2}(t))
と、1 本前と 2 本前の列から決まる。z が負の列は、光の届いていない外側(背景)。

くり返しの段数はいつも 2 のべき乗になる。1 周期ぶんを 1 つの大きな整数のビットで持ち、
排他的論理和の累積をビット演算でまとめて計算する。

    python diagonal_periods.py           測って results/diagonal_periods.csv に書く
    python diagonal_periods.py --check   測り直して保存済みの表と比べ、規則どおりに計算した模様とも見比べる。
                                         no_walk_8.lean と last_9.lean の定義が、v0.9 と remaining_28.lean と同じ文かも調べる

Python 3.12、標準ライブラリだけ。
"""

import csv
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
V09 = HERE.parent / "v09_walk_this_way" / "oeis_empirical_15.lean"
LEAN = HERE / "no_walk_8.lean"
LEAN28 = HERE / "remaining_28.lean"
LEAN9 = HERE / "last_9.lean"
TABLE = HERE / "results" / "diagonal_periods.csv"
RULES = (30, 45, 75)
ZMAX = 63

# 中と右から決まる値 g。F は全部のビットが 1 の数(否定に使う)。
G = {
    30: lambda c, r, F: c | r,
    45: lambda c, r, F: c | (r ^ F),
    75: lambda c, r, F: (c ^ F) | r,
}


def rule(R, l, c, r):
    return (R >> (4 * l + 2 * c + r)) & 1


def background(R):
    """外側の列。(ビット, 長さ)"""
    seq = [0]
    while True:
        seq.append(rule(R, seq[-1], seq[-1], seq[-1]))
        if len(seq) >= 3 and seq[-1] == seq[0] and seq[-2] == seq[1]:
            break
    bits = seq[:2] if seq[1] != seq[0] else seq[:1]
    return sum(b << i for i, b in enumerate(bits)), len(bits)


def stretch(col, n):
    """1 周期ぶんの列を、長さ n までくり返す。"""
    bits, m = col
    while m < n:
        bits |= bits << m
        m *= 2
    return bits


def shortest(bits, n):
    """くり返しの段数を、半分にできる限り半分にする。"""
    while n > 1:
        h = n // 2
        low = bits & ((1 << h) - 1)
        if low != bits >> h:
            break
        bits, n = low, h
    return bits, n


def diagonals(R, zmax=ZMAX):
    """z = 0, 1, …, zmax の列を (ビット, くり返しの段数) で返す。"""
    g = G[R]
    two, one = background(R), background(R)
    out = []
    for z in range(zmax + 1):
        n = max(one[1], two[1])
        F = (1 << n) - 1
        inc = g(stretch(one, n), stretch(two, n), F)
        y = inc
        k = 1
        while k < n:
            y ^= (y << k) & F
            k *= 2
        cur = (y << 1) & F
        if z == 0:
            cur ^= F
        if (y >> (n - 1)) & 1:
            cur |= (cur ^ F) << n
            n *= 2
        col = shortest(cur, n)
        out.append(col)
        two, one = one, col
    return out


def table():
    rows = []
    for R in RULES:
        for z, (_, n) in enumerate(diagonals(R)):
            rows.append({"rule": R, "z": z, "period": n, "log2_period": n.bit_length() - 1})
    return rows


def simulate(R, T):
    """規則どおりに T 段計算し、右端から z 列目を返す関数を作る。"""
    N = 2 * T
    F = (1 << (2 * N + 1)) - 1
    row = 1 << N
    rows = [row]
    for _ in range(T - 1):
        row = ((row << 1) ^ G[R](row, row >> 1, F)) & F
        rows.append(row)
    return lambda t, z: (rows[t] >> (t - z + N)) & 1


def definitions(path, names):
    """Lean のファイルから、名前の定義の文を取り出す(説明のコメントは含めない)。"""
    text = path.read_text(encoding="utf-8")
    out = []
    for name in names:
        m = re.search(rf"^(?:def|abbrev) {name}\b.*?(?=\n\n|\n(?:abbrev|def|theorem|/-))", text, re.S | re.M)
        out.append(m.group(0) if m else None)
    return out


def same_definitions():
    v09 = ("rule", "cell", "seg", "row", "rep", "Blocks", "Shape", "tail", "ev", "bg")
    copies = ("CopiesRight", "CopiesLeft")
    a = definitions(LEAN, v09) == definitions(V09, v09) and None not in definitions(V09, v09)
    b = definitions(LEAN, copies) == definitions(LEAN28, copies) and None not in definitions(LEAN, copies)
    # last_9.lean は、規則・模様・背景が v0.9 と、斜めの列と写しの型が no_walk_8.lean と同じ文
    c = definitions(LEAN9, ("rule", "cell", "bg")) == definitions(V09, ("rule", "cell", "bg"))
    d = definitions(LEAN9, ("diag",) + copies) == definitions(LEAN, ("diag",) + copies)
    e = None not in definitions(LEAN9, ("rule", "cell", "bg", "diag") + copies)
    return a and b and c and d and e


def check():
    ok = True
    if same_definitions():
        print("no_walk_8.lean と last_9.lean の定義は、v0.9 と remaining_28.lean と同じ文")
    else:
        print("定義の文が違う")
        ok = False
    saved = [{k: int(v) for k, v in r.items()} for r in csv.DictReader(TABLE.open())]
    fresh = table()
    if saved != fresh:
        print("保存済みの表と一致しない")
        ok = False
    else:
        print(f"保存済みの表と一致　{len(fresh)} 行")
    T = 4096
    for R in RULES:
        cell = simulate(R, T)
        n_cols = 0
        for z, (bits, n) in enumerate(diagonals(R, 40)):
            if 2 * n > T:
                break
            for t in range(T):
                if cell(t, z) != (bits >> (t % n)) & 1:
                    print(f"規則 {R} の {z} 列目、{t} 段目が合わない")
                    ok = False
                    break
            n_cols += 1
        print(f"規則 {R}　右端から {n_cols} 列を、規則どおりの計算 {T} 段と比べた")
    print("一致" if ok else "不一致あり")
    return ok


def main():
    if "--check" in sys.argv:
        sys.exit(0 if check() else 1)
    rows = table()
    TABLE.parent.mkdir(exist_ok=True)
    with TABLE.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["rule", "z", "period", "log2_period"], lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    for R in RULES:
        print(R, [r["log2_period"] for r in rows if r["rule"] == R])


if __name__ == "__main__":
    main()
