"""規則 73 の逃げる壁を、Lean とは別に計算で確かめる。

    python wall_check.py    調べて、README に書いた値と合うかを確かめる

調べること
  1. 段 7m+3 で、マス 4m-4 が黒、その右の 5 マスが白(700 段まで)。真ん中の列は偶数段で黒(同じく 700 段まで)
  2. 段 7m+3 のマス 4m は白で、3 段後は黒。それより 4 マス以上外側では、端の 2 マスを除いて、どのマスも 3 段後と同じ
  3. 壁より内側をでたらめに変えても、壁とその外側は変わらない(480 通り、1 通りにつき 84 段)
  4. 静かな並び(横にくり返し、時間がたっても同じ並びに戻るもの)を壁の内側にしきつめると、必ず壁ぎわから崩れるか。
     横のくり返しが 24 マスまでのものを全部。真ん中で起きうる並びにしぼるため、奇数番目のマスが黒なら
     両どなりも黒、という性質(wall73.lean の odd_cells)を持つものだけを入れる。
     これは計算であって、証明ではない
  5. README にある壁の絵が、計算した模様と同じ
  6. wall73.lean と left30.lean の定義が、v0.11 の last_9.lean と同じ文

Python 3.12、標準ライブラリだけ。数秒。
"""

import random
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
V11 = HERE.parent / "v11_you_know_my_name" / "last_9.lean"


def step73(row, W, mask):
    """規則 73 で 1 段進める。黒になるのは、上の 3 マスが 白白白、白黒黒、黒黒白 のとき。
    ビット i がマス i。窓の両端の外は、端のマスと同じ色とみなす(端の影響は 1 段に 1 マスずつ入ってくる)。"""
    L = (row << 1) & mask | (row & 1)
    R = row >> 1 | (row >> (W - 1)) << (W - 1)
    n = row ^ mask
    return (n & ((L | R) ^ mask)) | (row & (L ^ R))


def run(T):
    """黒 1 マスから T 段。マス x はビット x + o。"""
    o = T + 2
    W = 2 * o + 1
    mask = (1 << W) - 1
    rows = [1 << o]
    for _ in range(T):
        rows.append(step73(rows[-1], W, mask))
    return rows, o, W, mask


def quiet_rows(n):
    """横のくり返しがちょうど n 組(2n マス)で、いつか必ず同じ並びに戻る行。
    偶数番目のマス e_i と、その右の奇数番目のマス o_i を、輪にして並べる。"""
    W = 2 * n
    mask = (1 << W) - 1

    def step(r):
        L = (r << 1 | r >> (W - 1)) & mask
        R = r >> 1 | (r & 1) << (W - 1)
        return ((r ^ mask) & ((L | R) ^ mask)) | (r & (L ^ R))

    states = []
    for e in range(1 << n):
        pairs = [i for i in range(n) if e >> i & 1 and e >> ((i + 1) % n) & 1]
        base = sum(1 << 2 * i for i in range(n) if e >> i & 1)
        for s in range(1 << len(pairs)):
            states.append(base | sum(1 << 2 * p + 1 for j, p in enumerate(pairs) if s >> j & 1))
    # 進め続けて、残った並びだけが、いつか必ず戻る並び
    live = set(states)
    while True:
        nxt = {step(r) for r in live}
        if len(nxt) == len(live):
            break
        live = nxt
    # 横のくり返しがもっと短いものは、短い方で数える
    short = [d for d in range(1, n) if n % d == 0]
    return sorted(r for r in live if all((r >> 2 * d | r << (W - 2 * d)) & mask != r for d in short))


def quiet_test(rows, o, passes=30, margin=24):
    """静かな並びを壁の内側にしきつめ、壁の 1 回(7 段、4 マス)ごとに、もとの並びのままの所が
    壁から何マス手前まで残っているかを測る。返すのは、並びの数と、最後まで壁の近くに残った数と、
    手前が margin マスを超えた回の一覧。"""
    m0 = 60
    t0 = 7 * m0 + 3
    right = 4 * passes + 7 * passes + 40      # 壁が進む分と、窓の右端の影響が入ってくる分
    left = 7 * passes + 80
    W = left + right
    mask = (1 << W) - 1
    outer = rows[t0] >> (o + 4 * m0 - 4) & ((1 << right) - 1)   # 壁とその外側
    count, kept, when = 0, 0, []
    for n in range(1, 13):
        for r in quiet_rows(n):
            count += 1
            tile = 0
            for k in range(-(-W // (2 * n)) + 1):
                tile |= r << 2 * n * k
            tile &= mask                                       # 全部が静かな並び
            real = (tile & ((1 << left) - 1)) | outer << left  # 壁から右を、本物に置きかえる
            calm = tile
            fell = None
            for p in range(1, passes + 1):
                for _ in range(7):
                    real, calm = step73(real, W, mask), step73(calm, W, mask)
                wall = left + 4 * p
                lo = 7 * p                                     # 窓の左端の影響が入っていない所から比べる
                diff = (real ^ calm) >> lo
                first = lo + ((diff & -diff).bit_length() - 1 if diff else W)
                if fell is None and wall - first > margin:
                    fell = p
            if wall - first <= margin:
                kept += 1
            when.append(fell)
    return count, kept, when


def picture(rows, o):
    """段 10、17、24、31、38 の、真ん中から右端まで。| の右が壁。"""
    out = []
    for m in range(1, 6):
        t = 7 * m + 3
        cells = "".join("#" if rows[t] >> (o + x) & 1 else "." for x in range(t + 1))
        out.append(f"{t:2d}  {cells[:4 * m - 4]}|{cells[4 * m - 4:]}")
    return "\n".join(out)


def definitions(path, names):
    text = path.read_text(encoding="utf-8")
    out = []
    for name in names:
        m = re.search(rf"^(?:def|abbrev|structure) {name}\b.*?(?=\n\n)", text, re.S | re.M)
        out.append(m.group(0) if m else None)
    return out


def main():
    ok = True

    def say(cond, text):
        nonlocal ok
        ok &= bool(cond)
        print("○" if cond else "×", text)

    rows, o, W, mask = run(720)
    at = lambda t, x: rows[t] >> (x + o) & 1
    say(all([at(7 * m + 3, 4 * m - 4 + i) for i in range(6)] == [1, 0, 0, 0, 0, 0] for m in range(100)),
        "壁　段 7m+3 のマス 4m-4 から右へ、黒・白・白・白・白・白(m = 0〜99)")
    say(all(at(t, 0) == (t % 2 == 0) for t in range(700)), "真ん中の列　偶数段で黒、奇数段で白(700 段まで)")
    say(all(at(7 * m + 3, 4 * m) == 0 and at(7 * m + 6, 4 * m) == 1 for m in range(100)),
        "境目　段 7m+3 のマス 4m は白、3 段後は黒(m = 0〜99)")
    say(all(at(7 * m + 3, x) == at(7 * m + 6, x) for m in range(100) for x in range(4 * m + 4, 7 * m + 2)),
        "外側　段 7m+3 のマス 4m+4 から右は、端の 2 マスを除いて、3 段後も同じ色")

    pic = picture(rows, o)
    print(pic)
    say(pic in (HERE / "README.md").read_text(encoding="utf-8"), "この絵は README と同じ")

    rng = random.Random(73)
    good = tried = 0
    for m in (0, 1, 2, 3, 5, 9, 14, 20, 40, 60):
        for _ in range(48):
            t0 = 7 * m + 3
            cut = o + 4 * m - 4
            row = rows[t0] >> cut << cut | rng.getrandbits(cut)
            same = True
            for n in range(1, 13):
                for _ in range(7):
                    row = step73(row, W, mask)
                c = cut + 4 * n
                same &= (row ^ rows[t0 + 7 * n]) >> c & ((1 << (W - c - 100)) - 1) == 0
            tried += 1
            good += same
    say(good == tried == 480, f"内側をでたらめに変えても、壁とその外側は同じ　{good} / {tried}")

    count, kept, when = quiet_test(rows, o)
    fell = [p for p in when if p is not None]
    say((count, kept, min(fell), max(fell)) == EXPECT,
        f"静かな並び {count} 通り。30 回後も、壁から 24 マス以内まで残っていたのは {kept} 通り。"
        f"24 マスより奥まで崩れたのは、早くて {min(fell)} 回目、遅くて {max(fell)} 回目")

    base = definitions(V11, ("rule", "cell", "bg"))
    zoom = ("rule", "cell", "bg", "Row", "Table", "Table.row", "Table.go", "read", "ZoomType", "walk")
    say(None not in base and definitions(HERE / "wall73.lean", ("rule", "cell", "bg")) == base
        and None not in definitions(V11, zoom) and definitions(HERE / "left30.lean", zoom) == definitions(V11, zoom),
        "Lean の定義は、v0.11 の last_9.lean と同じ文")
    print("一致" if ok else "不一致あり")
    return ok


EXPECT = (2932, 0, 3, 6)

if __name__ == "__main__":
    sys.exit(0 if main() else 1)
