"""2枚の壁の表と、README の数と図を確かめる。Python 3.10 以上の標準ライブラリだけ。

    python -B check.py            30秒ほど
    python -B check.py --run      g++ があれば、two_walls.cpp でも計算し直す(2分ほど)

two_walls.cpp とは別に、同じ決まりを素直に書き直して、狭い範囲で突き合わせる。そのうえで、
本当に長い並びを動かす計算とも比べる。
"""
import csv, itertools, random, subprocess, sys, tempfile
from pathlib import Path
import reach

HERE = Path(__file__).resolve().parent
README = (HERE / "README.md").read_text(encoding="utf-8")

def table(name):
    with open(HERE / "results" / name, encoding="utf-8", newline="") as f:
        return [{k: int(v) for k, v in r.items()} for r in csv.DictReader(f)]

# ---- 時計の決まり。0 はいま鳴っている、1 は次の段、2 はあと2段

def outside(i):
    """壁の始まりから右へ i 個目の時計(段 7m+3)"""
    return 0 if i == 0 else (i - 1) % 6 // 2

def step(row, left, right):
    ring = [left, *(x == 0 for x in row), right]
    return [x - 1 if x else 1 if ring[i] == ring[i + 2] else 2 for i, x in enumerate(row)]

def front_wall(shift, n=16):
    """段のずれ shift のときの前の壁。内側によらず決まっている部分"""
    row = [outside(i) for i in range(n + 30)]
    for _ in range(shift):
        row = step(row, False, False)
    return row[shift >= 4:][:n]

# ---- 素直に書いたグラフ

def moves(a, b, w, deep, front):
    """壁が1回動いたあとの (a, b) を全部。front が None なら、b の右の外は何でもよい"""
    long_a = [*a, *(outside(i) for i in range(13))]
    if front is None:
        now = [(long_a, [*b, x, y]) for x in range(3) for y in range(3)]
    else:
        now = [(long_a, [*b, *front])]
    for _ in range(7):
        new = []
        for p, q in now:
            common = p[deep - 1] == 0
            if common and (p[deep] == 0) != (q[0] == 0):
                continue                                # 共通の時計に違いが伝わる
            for x in (False, True)[:1 + (p[0] == 0)]:
                for y in (False, True)[:1 + (front is None and q[-1] == 0)]:
                    new.append((step(p, x, False), step(q, common, y)))
        now = new
    return {(tuple(p[2:2 + len(a)]), tuple(q[2:2 + len(b)])) for p, q in now
            if p[len(a) + 2:len(a) + 6] == [outside(i) for i in range(4)]
            and (front is None or q[len(b) + 2:len(b) + 8] == front[:6])
            and p[deep:deep + 2] == q[:2]}

def endless(states, w, deep, front):
    """前にも後ろにも限りなく続けられる状態だけを残す"""
    states = set(states)
    to = {s: moves(*s, w, deep, front) for s in states}
    while True:
        keep = {s for s in states if to[s] & states}
        keep &= set().union(*(to[s] for s in keep)) if keep else set()
        if keep == states:
            return states
        states = keep

def longest_gap(states, w, deep):
    """壁の頭(offset 0,1,2 が同時に鳴る)のない状態だけを通って、何回続けられるか"""
    bare = {s for s in states if s[1][w:w + 3] != (0, 0, 0)}
    to = {s: moves(*s, w, deep, None) & bare for s in bare}
    gap, layer = 0, bare
    while layer:                                        # gap 回続けられる状態を、1つずつ長くしていく
        gap, layer = gap + 1, {s for s in layer if to[s] & layer}
        assert gap <= len(bare), "頭を避け続ける道がある"
    return gap

def small_graph(ranges=((0, 7), (2, 3))):
    """右へ広げながら残る状態を数え、保存した表と比べる"""
    stand = {(r["disorder"], r["right"]): r["open_states"] for r in table("stand.csv")}
    head = {r["disorder"]: r for r in table("head.csv")}
    for w, limit in ranges:
        states = {(p, ()) for p in itertools.product(range(3), repeat=w + 2) if p[-1]}
        for right in range(-w, limit + 1):
            states = endless({(p, (*q, x)) for p, q in states for x in range(3)}, w, 2, None)
            if (w, right) in stand:
                assert len(states) == stand[w, right], (w, right, len(states))
            if right >= 0:
                assert not any(endless(states, w, 2, front_wall(shift)) for shift in range(7))
            if right == 3:
                assert (len(states), longest_gap(states, w, 2)) == (head[w]["states"], head[w]["longest_gap"])
    print("別に書いたグラフ: 乱れ" + "、".join(f"{w}個で右へ{n}個" for w, n in ranges) + "まで、残る状態の数と壁の頭の表が同じ。前に壁があると1つも残らない")

# ---- 本当に長い並びを動かす

def bits(row):
    return sum((x == 0) << i for i, x in enumerate(row)), sum((x == 2) << i for i, x in enumerate(row))

def run7(now, two, n):
    full = (1 << n) - 1
    history = []
    for _ in range(7):
        now, two = full & ~(now | two), now & (now << 1 ^ now >> 1) & full
        history.append((now, two))
    return history

def survive(middle, shift, lefts, size=45, limit=8):
    """左がでたらめな長い並びで、a と b の左側が同じままでいられる回数の最大"""
    wall = [outside(i) for i in range(90)]
    front, best = front_wall(shift, 70), 0
    fn, ft = bits(front[:6])
    tail_a, tail_b = bits(wall), bits([*middle, *front])
    for ln, lt in lefts:
        a = ln | tail_a[0] << size, lt | tail_a[1] << size
        b = ln | tail_b[0] << size, lt | tail_b[1] << size
        same, at = size, size + len(middle)
        for k in range(limit):
            ha, hb = run7(*a, size + 60), run7(*b, size + 60)
            mask = (1 << same) - 1
            if any((p[0] ^ q[0] | p[1] ^ q[1]) & mask for p, q in zip(ha, hb)):
                break
            a, b, same, at = ha[-1], hb[-1], same + 2, at + 2
            if (a[0] ^ b[0] | a[1] ^ b[1]) & (1 << same) - 1 or (b[0] >> at ^ fn | b[1] >> at ^ ft) & 63:
                break
            best = max(best, k + 1)
    return best

def longest(right, shift):
    """グラフで、真ん中の並びごとに、最長で何回続くか"""
    front = front_wall(shift)
    states = [(p, q) for p in itertools.product(range(3), repeat=2) for q in itertools.product(range(3), repeat=right + 1)]
    to, length = {s: moves(*s, 0, 2, front) for s in states}, dict.fromkeys(states, 0)
    changed = True
    while changed:
        changed = False
        for s in states:
            n = max((length[t] + 1 for t in to[s]), default=0)
            if n != length[s]:
                length[s], changed = n, True
    best = {}
    for (_, q), n in length.items():
        best[q] = max(best.get(q, 0), n)
    return best

def against_real_rows(right=3, shifts=range(7), tries=250):
    rng, saved = random.Random(73), {(r["right"], r["shift"]): r["longest"] for r in table("last.csv")}
    lefts = [bits([*(rng.randrange(3) for _ in range(44)), rng.choice((1, 2))]) for _ in range(tries)]
    count = 0
    for shift in shifts:
        best = longest(right, shift)
        assert max(best.values()) == saved[right, shift]
        for middle, n in best.items():
            assert survive(middle, shift, lefts) == n, (middle, shift, n)
            count += 1
    print(f"長い並びを動かす計算: 右へ{right}個、{count:,}通りの全部で、もつ回数がグラフと同じ")

# ---- README の図と数

def cells(ring_before, ring_now, first, last):
    """時計の並びを、規則73のマスに直す。first から last までの時計と、そのあいだのマス"""
    out = []
    for i in range(first, last + 1):
        out.append("." if ring_now >> i & 1 else "#")
        out.append("#" if ring_before >> i & 1 and ring_before >> i + 1 & 1 else ".")
    return "".join(out)

def picture(size=45, rows=6):
    """ニセの壁が、前の壁に近くて倒れるところ。左はでたらめ、間は11個。この間で、いちばん長くもつ例"""
    most = next(r["longest"] for r in table("last.csv") if r["right"] == 10 and r["shift"] == 0)
    rng = random.Random(7300)
    wall, best = [outside(i) for i in range(90)], None
    for _ in range(60000):
        left = [*(rng.randrange(3) for _ in range(44)), rng.choice((1, 2))]
        middle = [0, 0, 0, 1, 1, *(rng.randrange(3) for _ in range(6))]
        if middle[-1] == 0:
            continue
        n = survive(middle, 0, [bits(left)])
        if best is None or n > best[0]:
            best = n, left, middle
            if n == most:
                break
    n, left, middle = best
    row, lines = bits([*left, *middle, *wall]), []
    for k in range(1, rows + 1):
        history = run7(*row, size + 100)
        row, before = history[-1], history[-2]
        x, y = size + 2 * k, size + 2 * k + len(middle)
        text = cells(before[0], row[0], x - 8, y + 6)
        lines.append(f"{k}回  {text[:14]}|{text[14:14 + 2 * len(middle)]}|{text[14 + 2 * len(middle):]}")
    return n, lines

def readme_numbers():
    stand = table("stand.csv")
    reaches = {}
    for r in stand:
        assert r["standing"] == 0
        reaches[r["disorder"]] = max(reaches.get(r["disorder"], 0), r["right"])
    for w, right in reaches.items():
        assert {r["right"] for r in stand if r["disorder"] == w} == set(range(right + 1))
        assert f"| {w}個({2 * w}マス) | {right + 1}個({2 * (right + 1)}マス) | 0 |" in README, (w, right)
    head = table("head.csv")
    for r in head:
        assert r["without_head"] == 0
        assert f"| {r['disorder']}個({2 * r['disorder']}マス) | {r['longest_gap'] + 1}回 |" in README, r
    last = {}
    for r in table("last.csv"):
        if r["shift"] == 0:
            last[r["right"] + 1] = r["longest"]
    assert list(last) == list(range(2, max(last) + 1)) and min(last.values()) >= 0
    assert "| 間(時計の個数) | " + " | ".join(map(str, last)) + " |" in README
    assert "| もつ回数 | " + " | ".join(map(str, last.values())) + " |" in README, list(last.values())
    saved = table("reach.csv")
    for r in saved:
        assert r["undecided"] == 0 and r["reached"] + r["vanished"] == r["changes"]
        assert f"| {r['step']:,} | {r['changes']:,} | {r['vanished']:,} | {r['reached']:,} | 0 |" in README, r
    total = [sum(r[k] for r in saved) for k in ("changes", "vanished", "reached")]
    assert "{:,}回変えて、{:,}回は途中で消え、残りの{:,}回は全部".format(*total) in README, total
    print("README の表と数: 保存した表と同じ")

def reach_again(steps=(248, 500, 1004)):
    saved = {r["step"]: list(r.values()) for r in table("reach.csv")}
    for t0 in steps:
        assert reach.row(t0) == saved[t0]
    print(f"部屋の中を1か所変える実験: 段 {'、'.join(map(str, steps))} の分を計算し直して同じ")

def rerun():
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d) / "two_walls"
        subprocess.run(["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", "-o", str(exe), str(HERE / "two_walls.cpp")], check=True)
        def run(*args):
            return subprocess.run([str(exe), *map(str, args)], capture_output=True, text=True, check=True).stdout.split()[1:]
        saved = {name: (HERE / "results" / f"{name}.csv").read_text(encoding="utf-8").split() for name in ("stand", "last", "head")}
        for args in ((0, 24), (4, 14), (7, 11)):
            assert set(run("stand", *args)) <= set(saved["stand"])
        assert set(run("last", 9)) <= set(saved["last"])
        for r in table("head.csv"):
            assert set(run("head", r["disorder"], r["deep"])) <= set(saved["head"])
    print("two_walls.cpp で計算し直した分も、保存した表と同じ")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    readme_numbers()
    n, lines = picture()
    assert "\n".join(lines) in README, "\n" + "\n".join(lines)
    print(f"README の図: 計算どおり({n}回までは左がそろったまま)")
    small_graph()
    for right in (3, 4, 5):
        against_real_rows(right)
    reach_again()
    if "--run" in sys.argv:
        rerun()
