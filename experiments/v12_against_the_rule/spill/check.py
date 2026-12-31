"""#SPILL! の証明で使う有限の検査と、表の数え直し。Python 3.10 以上の標準ライブラリだけ。

    python -B check.py            証明の検査と、10万段までの別計算
    python -B check.py --run      g++ があれば spill.cpp も160万段まで計算し直す
"""
import csv, subprocess, sys, tempfile
from collections import deque
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
BIT = (0, 1)

def must(ok, what):
    if not ok:
        sys.exit("だめ: " + what)
    print("合格:", what)

def step(w, left, right):
    """待ち時間の列を1段進める。left と right は両外の時計が今鳴るか"""
    f = [left] + [int(x == 0) for x in w] + [right]
    return tuple(x - 1 if x else 1 + (f[i] != f[i + 2]) for i, x in enumerate(w))

def three(w, lefts=None):
    """3段後にありうる列。外側は毎段自由。lefts を渡すと左外だけ決まった通りに鳴る"""
    s = {w}
    for i in range(3):
        s = {step(x, l, r) for x in s for l in ((lefts[i],) if lefts else BIT) for r in BIT}
    return s

def alternating(a):
    """先頭から 1,0,1,0,… がいくつ続くか"""
    n = 0
    while n < len(a) and a[n] == (n + 1) % 2:
        n += 1
    return n

# ---- 1 受け渡しの条件。前方 a1,a2,… の左外は、渡す時計なので 1,0,0 と鳴る
def pass_rule():
    for a in product(range(3), repeat=6):
        for b in three(a, (1, 0, 0)):
            # 渡す時計が3段後に鳴るのは a1 が今鳴らないとき、かつそのときに限る
            if (a[0] != 0 and b[0] == 0) != (a[0] == 1 and a[1] != 1):
                return False
    return True

# ---- 2 交互の列は、右端から3段に1個ずつしか崩れない。渡る回数の下の限り
def erosion():
    inside = all({x[1] for x in three(w)} == {1 - w[1]} for w in ((1, 0, 1), (0, 1, 0)))
    near = all(b[0] == 0 and alternating(b[1:]) >= alternating(a) - 2
               for a in product(range(3), repeat=8) if 2 <= alternating(a) <= 6
               for b in three(a, (1, 0, 0)))
    return inside and near

# ---- 3 1回渡ると、長さの半分（切り捨て）はちょうど1減る。例外は「奇数個のすぐ後が2」だけ
def exact_near():
    for a in product(range(3), repeat=8):
        k = alternating(a)
        if k > 6 or (k % 2 and a[k] == 2):
            continue
        for b in three(a, (1, 0, 0)):
            passed = a[0] != 0 and b[0] == 0
            if k < 2 and passed or k >= 2 and not (passed and alternating(b[1:]) // 2 == k // 2 - 1):
                return False
    return True

def exact_far():
    # 右端の近くの6個。先頭4個が交互で、5個目で初めて違う
    for last in BIT:                                   # 交互の最後の待ち。1なら奇数個、0なら偶数個
        good = [last if (3 - q) % 2 == 0 else 1 - last for q in range(4)]
        for x in range(3):
            if x == 1 - last or (last == 1 and x == 2):
                continue
            for y in range(3):
                for b in three(tuple(good) + (x, y)):
                    # 3段後も交互なら全部 0 と 1 が入れかわっている。伸びていないこと
                    want = [1 - v for v in good] + [last]
                    reach = 4 if last else 5
                    if all(b[q] == want[q] for q in range(1, reach)):
                        return False
    return True

# ---- 4 2回渡った後に「奇数個のすぐ後が2」となる、いちばん短い列
def shortest_exception():
    """左から1文字ずつ読んで6段先を出す。左外は 1,0,0,1,0,0（後ろの2つは結果に関係しない）"""
    start = (tuple((l, None) for l in (1, 0, 0, 1, 0, 0)), 0, False, False)
    seen, queue = {start}, deque([(start, ())])
    while queue:
        (mem, stage, begun, middle), word = queue.popleft()
        for new in range(3):
            if not begun and new == 0:                 # 最初の受け渡しができない
                continue
            r, m, out, half, ok = new, list(mem), None, middle, True
            for j in range(7):
                if j == 3 and not half:                # 3段後には、先頭の時計が鳴る
                    if r != 0:
                        ok = False
                        break
                    half = True
                if j == 6:
                    out = r
                    break
                l, x = m[j]
                if x is None:
                    m[j] = (l, r)
                    break
                m[j] = (int(x == 0), r)
                r = x - 1 if x else 1 + (l != (r == 0))
            if not ok:
                continue
            s = stage
            if out is not None:                        # 0 0 のあと (10)^m 1 2 を探す
                if stage < 2:
                    if out:
                        continue
                    s = stage + 1
                elif stage == 2:
                    if out != 1:
                        continue
                    s = 3
                elif out == 2:
                    return word + (new,)
                elif out == 0:
                    s = 2
                else:
                    continue
            state = (tuple(m), s, True, half)
            if state not in seen:
                seen.add(state)
                queue.append((state, word + (new,)))

def passes_from(word):
    """前方を word、その先を待ち1の列として、（渡る回数、2回後の交互の長さ、2回後の前方）"""
    a, n, k = tuple(word) + (1,) * 200, 0, None
    seen = None
    while True:
        if n == 2:
            k, seen = alternating(a), a
        if not (a[0] == 1 and a[1] != 1):
            return n, k, seen
        for l in (1, 0, 0):
            a = step(a, l, 0)[:-1]                     # 右端は分からなくなるので捨てる
        a, n = a[1:], n + 1

# ---- 5 たくさん渡るなら交互の列が長い（斜めの定理の左右反転）
def two_windows():
    one = {u for u in range(3) if any(b[1:] == (0, 1) for b in three((0, 1, u)))}
    two = {}
    for u, v in product((0, 2), range(3)):
        for b in three((0, 1, u, v)):
            if b[1:3] == (0, 1) and b[3] in (0, 2):
                two.setdefault((u, v), set()).add(b[3])
    return one == {0, 2} and set(two) == {(0, 1), (2, 0), (2, 1)} and all(x == {0} for x in two.values())

# ---- 6 元のマスを直接動かして数え直す。1行を1つの整数にする
def cells(limit):
    """位置 0 から右だけ。時計 i と i+1 が段 t に同時に鳴ることは、段 t+1 に位置 2i+1 が黒いこと"""
    top = limit + 300
    keep = []
    row = 1                                            # ビット x が位置 x
    size = 2
    for t in range(top + 2):
        keep.append(row & (1 << 130) - 1)
        size = t + 4
        full = (1 << size) - 1
        # 広がりの外は、偶数段で白、奇数段で黒
        if t % 2:
            row |= full & ~((1 << t + 1) - 1)
        left, right = (row << 1 | row >> 1 & 1) & full, row >> 1 | (t % 2) << size - 1
        # 次に黒いのは 000 011 110
        row = (~left & ~row & ~right | ~left & row & right | left & row & ~right) & full
    count, first, twice, differ = [], [], 0, 0
    for t in range(1, limit + 1):
        n = 0
        while keep[t + 1 + 3 * n] >> 2 * n + 1 & 1:
            if n == len(count):
                count.append(0)
                first.append(t)
            count[n] += 1
            n += 1
        n -= 1
        if n >= 2:
            k = 0                                      # 時計 4,5,… が、次の段で白、今は白、…の順
            while True:
                white_now = not keep[t + 6] >> 2 * (4 + k) & 1
                white_next = not keep[t + 7] >> 2 * (4 + k) & 1
                if not (white_now if k % 2 else not white_now and white_next):
                    break
                k += 1
            twice += 1
            differ += n != 2 + k // 2
    return count, first, twice, differ

def table(path):
    with open(path, encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    main = [r for r in rows if r["passes"].isdigit()]
    rest = {r["passes"]: int(r["count"]) for r in rows if not r["passes"].isdigit()}
    return main, rest

def main():
    must(pass_rule(), "渡る条件は、受け手の待ちが1で、右隣が次の段で鳴らないこと")
    must(erosion(), "交互の列は3段に1個しか崩れず、渡る回数は 2+⌊K/2⌋ 以上")
    must(exact_near() and exact_far(), "例外の並びでなければ、⌊K/2⌋ は1回ごとにちょうど1減る")
    w = shortest_exception()
    n, k, seen = passes_from(w)
    print("    例:", "".join(map(str, w)), "回数", n, "長さ", k, "2回後", "".join(map(str, seen[:k + 1])))
    must(k == 15 and seen[k] == 2 and n == 10 != 2 + k // 2, "例外の並びは、2回後の長さ K が15以上でしか出ない。選んで置けば実際に式が外れる")
    must(two_windows(), "3k-2 回以上渡るなら、長さ 2k-1 以上の交互の列がある（2つの窓）")
    count, first, twice, differ = cells(100_000)
    main_, rest = table(HERE / "results" / "at100000.csv")
    must(count == [int(r["count"]) for r in main_] and first == [int(r["first"]) for r in main_]
         and twice == rest["twice"] and differ == rest["differ"] == 0, "10万段までの回数は、元のマスからの別計算と同じ")
    rows, rest = table(HERE / "results" / "at16000000.csv")
    text = (HERE / "README.md").read_text(encoding="utf-8")
    lines = []
    for i, r in enumerate(rows):
        c = int(r["count"])
        after = int(rows[i + 1]["count"]) if i + 1 < len(rows) else 0
        rate = [f"{100 * v / c:.1f}%" if c >= 1000 else "—" for v in (int(r["ready"]), int(r["quiet"]), after)]
        lines.append(f"| {i} | {c:,} | {int(r['first']):,} | " + " | ".join(rate) + " |")
    must("\n".join(lines) in text and f"{rest['twice']:,}件" in text and rest["differ"] == rest["odd_then_two"] == 0
         and "".join(map(str, w)) in text, "README の表と数は、保存した結果と同じ")
    if "--run" in sys.argv:
        with tempfile.TemporaryDirectory() as d:
            exe = str(Path(d) / "spill")
            subprocess.run(["g++", "-O3", "-march=native", "-std=c++17", "-o", exe, str(HERE / "spill.cpp")], check=True)
            for s in (100_000, 1_600_000):
                out = subprocess.run([exe, str(s)], check=True, capture_output=True, text=True).stdout
                must(out == (HERE / "results" / f"at{s}.csv").read_text(), f"spill.cpp を {s:,} 段まで再計算")

if __name__ == "__main__":
    main()
