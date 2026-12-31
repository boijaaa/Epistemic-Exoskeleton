"""静かな並びの表と、README の数と図を確かめる。Python 3.10 以上の標準ライブラリだけ。

    python -B check.py            1分ほど
    python -B check.py --run      g++ があれば、quiet.cpp でも計算し直す(2分ほど)

quiet.cpp とは別に、同じ決まりを素直に書き直して、小さい並びで突き合わせる。
"""
import csv, itertools, random, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
README = (HERE / "README.md").read_text(encoding="utf-8")

def table(name):
    with open(HERE / "results" / name, encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))

# ---- 時計の決まり。0 はいま鳴っている、1 は次の段、2 はあと2段

def step(row, left, right):
    ring = [left, *(x == 0 for x in row), right]
    return tuple(x - 1 if x else 1 if ring[i] == ring[i + 2] else 2 for i, x in enumerate(row))

def turn(v):
    """輪を1段動かす"""
    return step(v, v[-1] == 0, v[0] == 0)

def repeat(v, n):
    return tuple(v[i % len(v)] for i in range(n))

def name(v):
    return "".join(map(str, v))

def quiet(m):
    """時間がたつと自分に戻る状態。くり返しが m より短いものは除く"""
    states = set(itertools.product(range(3), repeat=m))
    while True:
        new = {turn(v) for v in states}
        if len(new) == len(states):
            break
        states = new
    return {v for v in states if not any(m % d == 0 and v == v[d:] + v[:d] for d in range(1, m))}

def rotations(v):
    return [v[d:] + v[:d] for d in range(len(v))]

def kinds_again(limit=10):
    """一覧を作り直して、保存した表と比べる"""
    saved = {(int(r["cells"]), r["pattern"]): int(r["period"]) for r in table("kinds.csv")}
    count = 0
    for m in range(1, limit + 1):
        left = quiet(m)
        while left:
            first = v = next(iter(left))
            same, period = set(), 0
            while True:
                same.update(rotations(v))
                v, period = turn(v), period + 1
                if v == first:
                    break
            assert saved.pop((2 * m, min(map(name, same)))) == period
            left -= same
            count += 1
    assert all(cells > 2 * limit for cells, _ in saved)
    print(f"静かな並びの一覧: 1組{2 * limit}マスまでの{count}種類が、作り直したものと同じ")

def neighbour_decides():
    """どの静かな並びの、どの場所、どの瞬間でも、右どなりの時計1つの選び方で、境目の時計が次に鳴る間隔を変えられる"""
    silent, count = {0: 1, 1: 2, 2: 1}, 0               # 境目が鳴る瞬間に、鳴っていない右どなり
    for r in table("kinds.csv"):
        v = tuple(map(int, r["pattern"]))
        for _ in range(int(r["period"])):
            for q in rotations(v):
                gaps = set()
                for right in (q[-1], silent[q[-1]]):    # いっしょに鳴る隣と、鳴らない隣
                    w, edge = q, q[-1]
                    for _ in range(q[-1] + 1):
                        left = w[-2 % len(w)] == 0
                        edge = edge - 1 if edge else 1 if left == (right == 0) else 2
                        right, w = right - 1 if right else 1, turn(w)
                    gaps.add(edge)
                assert gaps == {1, 2}, (r["pattern"], name(q))
                count += 1
            v = turn(v)
    print(f"隣しだい: 126種類の{count:,}通りの境目すべてで、隣の時計1つの選び方で、次に鳴る段が変わる")

# ---- 壁と同じ速さで広がれるか。素直に書いたもの

def move(v):
    """7段たって、枠が時計2個ぶん右へ動いたときの V"""
    for _ in range(7):
        v = turn(v)
    return repeat(v[2 % len(v):] + v[:2 % len(v)], len(v))

def after(v, x, outsides, is_wall=False):
    """V|x の右に outsides のどれかを置いて7段。枠の左が V のままなら、新しい窓を返す。壁なら、壁が続くことも見る"""
    found = set()
    for z in outsides:
        w, row = v, x + z
        for _ in range(7):
            if w[-1] == 0 and (row[0] == 0) != (w[0] == 0):
                break
            row, w = step(row, w[-1] == 0, False), turn(w)
        else:
            goes_on = not is_wall or row[2 + len(x):][:5] == z[:5]
            if row[:2] == repeat(w, 2) and goes_on:
                found.add(row[2:2 + len(x)])
    return found

FAR = list(itertools.product(range(3), repeat=6))       # 7段では、右の6個より遠くは窓に届かない

def after_free(v, x):
    """右の外の時計が、いつ鳴ってもよいことにした場合。quiet.cpp と同じく、本物の時計には無理な鳴り方も許す"""
    now, w = {x + z for z in itertools.product(range(3), repeat=2)}, v
    for _ in range(7):
        new = set()
        for row in now:
            if w[-1] == 0 and (row[0] == 0) != (w[0] == 0):
                continue
            for right in (False, True)[:1 + (row[-1] == 0)]:
                new.add(step(row, w[-1] == 0, right))
        now, w = new, turn(w)
    return {row[2:] for row in now if row[:2] == repeat(w, 2)}

def loops(nodes, to):
    """強連結成分"""
    low, num, stack, on, parts = {}, {}, [], set(), []
    for s in nodes:
        if s in num:
            continue
        num[s] = low[s] = len(num)
        stack.append(s); on.add(s)
        call = [(s, iter(to[s]))]
        while call:
            x, rest = call[-1]
            for y in rest:
                if y not in num:
                    num[y] = low[y] = len(num)
                    stack.append(y); on.add(y); call.append((y, iter(to[y])))
                    break
                if y in on:
                    low[x] = min(low[x], num[y])
            else:
                call.pop()
                if call:
                    low[call[-1][0]] = min(low[call[-1][0]], low[x])
                if low[x] == num[x]:
                    part = []
                    while not part or part[-1] != x:
                        part.append(stack.pop()); on.discard(part[-1])
                    parts.append(part)
    return parts

def wall(s, n=18):
    """段のずれ s のときの本物の壁。内側によらず決まっている部分"""
    row = tuple(0 if i == 0 else (i - 1) % 6 // 2 for i in range(n + 30))
    for _ in range(s):
        row = step(row, False, False)
    return row[s >= 4:][:n]

def spread_again(sizes=((1, 4), (2, 4), (4, 12), (5, 4), (6, 12), (7, 12), (8, 12))):
    """窓を広げながら、見込みの残る状態を数える。右の外に本当の並びを全部置いた結果が、その中に収まることも見る"""
    saved = {(r["cells"], r["placement"]): r for r in table("spread.csv")}
    walls, count = [wall(s) for s in range(7)], 0
    for m, limit in sizes:
        left = quiet(m)
        while left:
            orbit, v = [], next(iter(left))
            while v in left:
                left.remove(v); orbit.append(v); v = move(v)
            row = saved[str(2 * m), min(map(name, orbit))]
            assert int(row["phases"]) == len(orbit)
            now = {(v, ()) for v in orbit}
            for r in range(1, limit + 1):
                wide = {(v, x + (d,)) for v, x in now for d in range(3)}
                to = {(v, x): [(move(v), y) for y in after_free(v, x) if (move(v), y) in wide] for v, x in wide}
                now = set()
                for part in loops(wide, to):
                    if (len(part) > 1 or part[0] in to[part[0]]) and any(x[0] != v[0] for v, x in part):
                        now.update(part)
                if r <= 4:
                    assert all(after(v, x, FAR) <= after_free(v, x) for v, x in now)
                if r % 4 == 0:
                    assert len(now) == int(row[f"at{r}"]), (row, r, len(now))
                for w in walls:                         # 本物の壁でふさいで、輪が残らないこと
                    to = {(v, x): [(move(v), y) for y in after(v, x, [w], True) if (move(v), y) in now] for v, x in now}
                    alive = set(now)
                    while alive != (alive := {s for s in alive if any(t in alive for t in to[s])}):
                        pass
                    assert not alive
                if not now:
                    assert int(row["seen"]) == r and int(row["left"]) == 0
                    break
            count += 1
    print(f"広がれるか: 1組16マスまでの{count}通りの置き方で、見込みの残る数が、別に書いた計算と同じ")

# ---- でたらめな相手

def run(now, two, full):
    return full & ~(now | two), now & (now << 1 ^ now >> 1) & full

def bits(row):
    return sum((x == 0) << i for i, x in enumerate(row)), sum((x == 2) << i for i, x in enumerate(row))

def duel_again(steps=1500, tries=12):
    rng = random.Random(1973)
    speed = {(r["cells"], r["pattern"]): float(r["speed"]) for r in table("kinds.csv")}
    worst = 0
    for key in (("4", "01"), ("8", "0011"), ("12", "002211"), ("20", "0000011011"), ("32", "0000000011111111")):
        v, total = tuple(map(int, key[1])), 0
        for _ in range(tries):
            left = steps + 60
            row = repeat(v[(d := rng.randrange(len(v))):] + v[:d], left + steps // 2 + 60)
            a, b = bits(row), bits(row[:left] + tuple(rng.randrange(3) for _ in row[left:]))
            full, start = (1 << len(row)) - 1, 0
            for t in range(steps):
                a, b = run(*a, full), run(*b, full)
                if t + 1 == steps // 5:
                    start = (a[0] ^ b[0] | a[1] ^ b[1])
            end = a[0] ^ b[0] | a[1] ^ b[1]
            total += 2 * ((end & -end).bit_length() - (start & -start).bit_length()) / (steps - steps // 5)
        worst = max(worst, abs(total / tries - speed[key]))
    assert worst < 0.04, worst
    print("でたらめな相手: 5種類の速さが、別の乱数で計算し直したものとほぼ同じ(差は0.04マス未満)")

def picture(pattern=(0, 0, 1, 1), quiet_clocks=26, width=33, rows=9):
    """静かな並びが、でたらめな相手に押し負けるところ。| の左が、まだ静かなまま"""
    rng = random.Random(46)
    far = 80
    pure = repeat(pattern, far + quiet_clocks + far)
    row = pure[:far + quiet_clocks] + tuple(rng.randrange(3) for _ in range(far))
    lines = []
    def cells(before, now):
        out = []
        for i in range(far, far + width):
            out.append("." if now[i] == 0 else "#")
            out.append("#" if before[i] == before[i + 1] == 0 else ".")
        return "".join(out)
    before, before_pure = row, pure
    row, pure = step(row, False, False), step(pure, False, False)
    for k in range(rows):
        a, b = cells(before, row), cells(before_pure, pure)
        edge = next(i for i in range(2 * width) if a[i] != b[i])
        lines.append(f"{7 * k:2d}段  {a[:edge]}|{a[edge:]}")
        for _ in range(7):
            before, before_pure = row, pure
            row, pure = step(row, False, False), step(pure, False, False)
    return lines

def readme_numbers():
    kinds, spread, hope = table("kinds.csv"), table("spread.csv"), table("hope.csv")
    groups = {(r["cells"], r["pattern"]): [] for r in kinds}
    for r in spread:
        groups[r["cells"], r["pattern"]].append(r)
        assert r["standing"] == "0"
    assert all(groups.values())
    open_ = {k: [r for r in v if int(r["left"])] for k, v in groups.items()}
    open_ = {k: v for k, v in open_.items() if v}
    n, closed = len(kinds), len(kinds) - len(open_)
    for text in (f"**{n}種類**", f"**{closed}種類**", f"**{len(open_)}種類**"):
        assert text in README, text
    lines = []
    for cells in range(2, 33, 2):
        a = sum(k[0] == str(cells) for k in groups)
        b = sum(k[0] == str(cells) for k in open_)
        if a:
            lines.append(f"| {cells} | {a} | {a - b} | {b} |")
    lines.append(f"| 合計 | {n} | {closed} | {len(open_)} |")
    assert "\n".join(lines) in README, "\n" + "\n".join(lines)
    gap = 2 * (min(int(r["seen"]) for v in open_.values() for r in v) - 1)
    assert f"間が{gap}マスまで" in README, gap
    widest = 2 * (max(int(r["seen"]) for v in open_.values() for r in v) - 1)
    assert f"（いちばん広いもので{widest}マス）" in README, widest
    speeds = sorted(-float(r["speed"]) for r in kinds)
    assert f"{speeds[0]:.2f}マスから{speeds[-1]:.2f}マス" in README, speeds
    best = [int(r["left"]) for r in hope if r["shift"] == "5"]
    assert "| 残る形 | " + " | ".join(f"{x:,}" for x in best) + " | 0 |" in README, best
    assert max(len([1 for r in hope if r["shift"] == str(s)]) for s in range(7)) == len(best)
    print("README の表と数: 保存した表と同じ")

def rerun():
    with tempfile.TemporaryDirectory() as d:
        exe = str(Path(d) / "quiet")
        subprocess.run(["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", "-Wno-stringop-overflow", "-o", exe, str(HERE / "quiet.cpp")], check=True)
        def run_(*args):
            return subprocess.run([exe, *args], capture_output=True, text=True, check=True).stdout.splitlines()
        def saved(name_):
            return (HERE / "results" / name_).read_text(encoding="utf-8").splitlines()
        assert run_("kinds", "16") == saved("kinds.csv")
        assert run_("hope", "1122", "37") == saved("hope.csv")
        new = run_("spread", "12", "200000")
        assert new == saved("spread.csv")[:len(new)] and len(new) > 100
    print("quiet.cpp で計算し直した分も、保存した表と同じ")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    readme_numbers()
    lines = picture()
    assert "\n".join(lines) in README, "\n" + "\n".join(lines)
    print("README の図: 計算どおり")
    kinds_again()
    neighbour_decides()
    spread_again()
    duel_again()
    if "--run" in sys.argv:
        rerun()
