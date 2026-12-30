"""時計の列が規則73と同じであること、波、保存した表を確かめる。Python 3.10 以上の標準ライブラリだけ。

    python -B check.py            全部で数秒
    python -B check.py --run      g++ があれば、探索の表の一部と、長い計算のはじめの部分も計算し直す(1分ほど)
"""
import csv, itertools, random, subprocess, sys, tempfile
from array import array
from pathlib import Path

HERE = Path(__file__).resolve().parent

def rule73(a, b, c):
    return 73 >> (4 * a + 2 * b + c) & 1

def table(path):
    with open(HERE / path, encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))

def ring_rows(steps):
    """時計の決まりどおりに1個ずつ動かす。段ごとに、鳴っている時計の番号の集まりを返す"""
    n = 3 * steps // 2 + 8                          # 端から1段に1個ずつ分からなくなるので、広めに始める
    wait = {i: int(i == 0) for i in range(-n, n + 1)}
    rows = []
    for _ in range(steps + 1):
        now = {i for i, w in wait.items() if w == 0}
        rows.append(now)
        wait = {i: w - 1 if w else 2 if (i - 1 in now) != (i + 1 in now) else 1 for i, w in wait.items() if abs(i) < n}
        n -= 1
    return rows

def same_as_rule73(steps=200):
    """黒1マスから規則73を1マスずつ計算し、時計の列と比べる"""
    rings = ring_rows(steps)
    n = 2 * steps + 8
    row = {x: int(x == 0) for x in range(-n, n + 1)}
    for t in range(steps + 1):
        for i in range(-t // 2 - 2, t // 2 + 3):    # 光の届く範囲(マスで -t から t)と、その少し外まで
            assert row[2 * i] == (i not in rings[t])
            assert row[2 * i + 1] == (t > 0 and i in rings[t - 1] and i + 1 in rings[t - 1])
        if t:                                       # 右端から4番目のマス
            assert row[t - 3] == (t % 4 < 2)
        n -= 1
        row = {x: rule73(row[x - 1], row[x], row[x + 1]) for x in range(-n, n + 1)}
    print(f"時計の列と規則73: {steps}段まで一致。右端から4番目のマスは、段を4で割った余りが0か1のときだけ黒い")
    return rings

def picture(rings, steps=12, side=8):
    lines = [f"{t:3d}  " + " ".join("●" if i in rings[t] else "・" for i in range(-side, side + 1)) for t in range(steps + 1)]
    assert "\n".join(lines) in (HERE / "README.md").read_text(encoding="utf-8"), "\n".join(lines)
    print("README の図: 計算どおり")

def bounds():
    search, clocks = table("results/search.csv"), table("results/search_clocks.csv")
    width = {int(r["moves"]): int(r["width"]) for r in search}
    assert len(width) == len(search)
    # ボイジャーで40回までは除いてある。その先で、まだ除いていない4の倍数
    left = next(k for k in itertools.count(44, 4) if k not in width)
    assert set(range(41, 58)) <= set(width)
    text = (HERE / "README.md").read_text(encoding="utf-8")
    assert f"7×{left}＝{7 * left}" in text
    for k, w in width.items():
        assert f"| {k} | {w:,} |" in text, (k, w)
    for r in clocks:                                # 壁の始まりの時計2個(4マス)を除くと、幅は2マスまでしか違わない
        assert abs(2 * int(r["clocks"]) - 4 - width[int(r["moves"])]) <= 2, r
    print(f"くり返しの表: {len(width)}通りの回数が全部消えた。時計の形の計算とも{len(clocks)}通りで合う。残る周期は {7 * left} 以上")

def wave():
    """壁より遅い波。時計 i は、リズム R を 6i 段遅れてくり返す"""
    def rhythm(message):
        gaps = [g for bit in message for g in [3, 3, 3, 2, 2, 2, 3, 2] + [2] * bit]
        return [0, *itertools.accumulate(gaps)]
    # 時計の決まりに合うかは、前後6段の中だけで決まる。ひと回りは20段なので、切れ目5つぶんの全部の組み合わせで足りる
    def fits(times):
        on = set(times)
        for a, b in zip(times, times[1:]):
            if times[0] + 6 <= a <= times[-1] - 6:
                assert b - a == (3 if (a - 6 in on) != (a + 6 in on) else 2)
    for message in itertools.product([0, 1], repeat=5):
        fits(rhythm(message))
    rng, cells = random.Random(73), 0
    for _ in range(20):                             # 規則73のマスに直して、1マスずつ確かめる
        times = rhythm([rng.randrange(2) for _ in range(12)])
        on, clocks = set(times), range(12)
        color = lambda t, x: int(t - 3 * x not in on) if x % 2 == 0 else int(t - 1 - 3 * (x - 1) in on and t - 1 - 3 * (x + 1) in on)
        for t in range(6 * 12 + 1, times[-1] - 1):
            for x in range(1, 2 * len(clocks) - 1):
                assert color(t + 1, x) == rule73(color(t, x - 1), color(t, x), color(t, x + 1))
                cells += 1
    print(f"壁より遅い波: どの0と1を乗せても時計の決まりに合う。規則73のマスでも {cells:,} か所で一致")

def near_wall(last):
    """時計の列を、大きな整数のビットで動かす。段 7k+3 の、壁ぎわ64個の並びを返す"""
    n = last // 2 + 70
    full = (1 << n) - 1
    now, two, out = full ^ 1, 0, {}
    for t in range(last + 1):
        if t % 7 == 3 and t // 7 >= 32:
            out[t // 7] = now >> (2 * (t // 7) - 64) & (1 << 64) - 1
        left, right = (now << 1 | now >> 1 & 1) & full, now >> 1 | (t % 2 == 0) << n - 1
        now, two = full & ~(now | two), now & (left ^ right)
    return out

def long_run(name, upto):
    rows = table(name)
    assert all(int(r["step"]) == 7 * int(r["moves"]) + 3 and r["repeats"] == "0" for r in rows)
    done = near_wall(7 * upto + 3)
    assert len(set(done.values())) == len(done)     # 同じ並びは1つもない
    old = [r for r in rows if int(r["moves"]) <= upto]
    assert all(f"{done[int(r['moves'])]:016x}" == r["clocks"] for r in old)
    return rows, old, done

def rerun(done):
    with tempfile.TemporaryDirectory() as d:
        def run(name, *args):
            exe = Path(d) / name
            if not exe.exists():
                subprocess.run(["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", "-o", str(exe), str(HERE / f"{name}.cpp")], check=True)
            return subprocess.run([str(exe), *map(str, args)], capture_output=True, text=True, check=True, encoding="utf-8").stdout.split()[1:]
        # 分類の補遺の表で、最短のくり返しが12、13、17、18回から次へ移る幅と、同じ幅で消えるはず
        ends, before = {}, None
        for r in table("../classification/wall73.csv"):
            now = r["shortest_up_to_32"]
            if now != before and before not in (None, "2"):
                ends[before] = r["width"]
            before = now
        assert list(ends) == ["12", "13", "17", "18"]
        assert [tuple(r.split(",")[:2]) for r in run("search", *ends)] == list(ends.items())
        saved = (HERE / "results/search.csv").read_text(encoding="utf-8").split()
        assert set(run("search", 41, 44, 46, 47, 49, 52)) <= set(saved)
        assert set(run("search_clocks", 41, 44)) <= set((HERE / "results/search_clocks.csv").read_text(encoding="utf-8").split())
        assert run("long_run", 1000000, Path(d) / "all")[:-1] == [",".join(r.values()) for r in table("results/long_run.csv") if int(r["step"]) <= 1000000]
        record = array("Q", (Path(d) / "all").read_bytes())
        assert all(record[k] == x for k, x in done.items())
    print(f"g++ で計算し直した分も、保存した表と一致。長い計算は、はじめの{len(done):,}回の記録の全部が、別の計算とも一致")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    picture(same_as_rule73())
    bounds()
    wave()
    rows, old, done = long_run("results/long_run.csv", 30000)
    assert int(rows[-1]["step"]) > 50_000_000
    print(f"長い計算の表: はじめの{len(old)}行は、別の計算で一致。段 {int(rows[-1]['step']):,} まで、同じ並びは1つも出ていない")
    if "--run" in sys.argv:
        rerun(done)
