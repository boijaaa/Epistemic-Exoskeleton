"""静かでない並びのくり返しを、別に書いた計算で数え直し、README の数と図も確かめる。Python 3.10 以上の標準ライブラリだけ。

    python -B check.py            1分ほど
    python -B check.py --run      g++ があれば、C++ のプログラムでも計算し直す(1分ほど加わる)

repeats.cpp と long73.cpp は1マスずつ、または64マスずつ持つ。ここでは1行をまるごと1つの整数にする。
"""
import csv, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
README = (HERE / "README.md").read_text(encoding="utf-8")

def table(name):
    with open(HERE / "results" / name, encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))

def walks():
    with open(HERE.parent / "classification" / "classification.csv", encoding="utf-8", newline="") as f:
        return {int(r["rule"]): r["walk"] for r in csv.DictReader(f)}

# ---- 決まり

def turn(rule, w, m):
    """m マスの輪を1段動かす。下のビットほど左"""
    full = (1 << m) - 1
    left, right = (w << 1 | w >> m - 1) & full, (w >> 1 | w << m - 1) & full
    return combine(rule, left, w, right, full)

def combine(rule, left, w, right, full):
    out = 0
    for k in range(8):
        if rule >> k & 1:
            out |= (left if k & 4 else ~left) & (w if k & 2 else ~w) & (right if k & 1 else ~right)
    return out & full

def quiet(rule, m):
    """動かすと、いつか自分に戻る並び"""
    words = set(range(1 << m))
    while True:
        new = {turn(rule, w, m) for w in words}
        if len(new) == len(words):
            return words
        words = new

def shorter(w, m):
    return any(m % d == 0 and (w >> d | w << m - d) & (1 << m) - 1 == w for d in range(1, m))

def rows(rule, steps):
    """段ごとの、広がりの中 [-t, t] の行"""
    row, back = 1, 0
    for t in range(steps + 1):
        yield t, row
        n = 2 * t + 3
        full = (1 << n) - 1
        wide = row << 1 | (1 | 1 << n - 1) * back             # 広がりの外は、いつも1色
        left, right = (wide << 1 | back) & full, wide >> 1 | back << n - 1
        row, back = combine(rule, left, wide, right, full), rule >> 7 * back & 1

def runs(row, n, m, least):
    """m マスごとに同じ列のうち、least マス以上のもの"""
    if n < least or least <= m:
        return
    same = ~(row ^ row >> m) & (1 << n - m) - 1
    need, k, z = least - m, 1, same
    while k < need and z:
        d = min(k, need - k)
        z &= z >> d
        k += d
    while z:
        x = (z & -z).bit_length() - 1
        rest = same >> x
        length = (~rest & rest + 1).bit_length() - 1
        yield x, length + m, row >> x & (1 << m) - 1
        z &= ~((1 << length + 1) - 1 << x)

def rules_again(steps=512, longest=12):
    """256規則の、はじめの512段までを数え直す"""
    for r in table("rules.csv"):
        rule, best, half = int(r["rule"]), 0, 0
        calm = {m: quiet(rule, m) for m in range(1, longest + 1)}
        for t, row in rows(rule, steps):
            for m in calm:
                for _, length, w in runs(row, 2 * t + 1, m, max(2, best + 1) * m):
                    if length // m > best and w not in calm[m] and not shorter(w, m):
                        best = length // m
            if t == steps // 2:
                half = best
        assert (half, best) == (int(r["at1"]), int(r["at2"])), rule
    print("256規則の表: 512段までの数が、別に書いた計算と同じ")

def rule_73_again(steps=3200):
    """規則73の列の長さを数え直す。4マスと8マスの静かでない並びが、2回続けて並ばないことも見る"""
    calm = {m: quiet(73, m) for m in range(1, 17)}
    best = dict.fromkeys(calm, 0)
    for t, row in rows(73, steps):
        for m in calm:
            for _, length, w in runs(row, 2 * t + 1, m, max(2 * m, best[m] + 1)):
                if length > best[m] and w not in calm[m] and not shorter(w, m):
                    best[m] = length
    assert {int(r["unit"]): int(r["at4"]) for r in table("start73.csv")} == {m: n for m, n in best.items() if n}, best
    print("規則73: 3,200段までの長さが、別に書いた計算と同じ。1組が奇数、4、8マスのものは、2回続けて並ばない")

def rule_90():
    """規則90は、2の累乗の1つ前の段で、白黒の交互が端から端まで並ぶ"""
    assert 0b01 not in quiet(90, 2) and 0b10 not in quiet(90, 2)
    count = 0
    for t, row in rows(90, 1023):
        if t & t + 1 == 0:
            assert row == sum(1 << 2 * i for i in range(t + 1))
            count += 1
    print(f"規則90: 1,023段までの{count}回とも、白黒の交互が端から端まで並ぶ")

def picture(w="#.", copies=8, steps=5):
    row, out = [c == "#" for c in w * copies], []
    for k in range(steps):
        out.append(f"{k}段後  " + "".join("#" if c else "." for c in row))
        row = [73 >> 4 * row[i - 1] + 2 * row[i] + row[(i + 1) % len(row)] & 1 for i in range(len(row))]
    return "\n".join(out)

def readme_numbers():
    walk, all_ = walks(), {int(r["rule"]): r for r in table("rules.csv")}
    at = lambda r: [int(r[f"at{i}"]) for i in range(1, 5)]
    yes, no = ([all_[k] for k, v in walk.items() if v == x] for x in ("yes", "no"))
    assert (len(yes), len(no), len(all_)) == (223, 32, 256)
    last, most = max(int(r["step"]) for r in yes), max(at(r)[3] for r in yes)
    assert f"遅いものでも{last}段で止まり、{most}回を超えなかった" in README, (last, most)
    assert all(at(r)[3] > at(r)[0] for r in no) and at(all_[73])[3] > at(all_[73])[0]
    for rule, label in ((110, "型あり"), (90, "型なし"), (169, "型なし"), (30, "型なし"), (75, "型なし"), (73, "未決")):
        line = f"| {rule} | {label} | " + " | ".join(f"{x:,}" for x in at(all_[rule])) + " |"
        assert line in README, line
    slow = {int(r["rule"]): r for r in table("slow.csv")}
    assert sorted(slow) == [30, 45, 73, 75, 86, 89, 101, 135, 149]
    assert all(at(r)[3] > at(r)[0] == at(all_[k])[3] for k, r in slow.items())
    for rule, label in ((30, "型なし"), (45, "型なし"), (75, "型なし"), (73, "未決")):
        line = f"| {rule} | {label} | " + " | ".join(map(str, at(slow[rule]))) + " |"
        assert line in README, line
    for r in table("far73.csv"):
        line = f"| {r['unit']} | " + " | ".join(r[f"at{i}"] for i in range(1, 6)) + f" | `{r['word']}` |"
        assert line in README, line
    assert picture() in README, "\n" + picture()
    print("README の表と図: 保存した表、計算と同じ")

def rerun():
    with tempfile.TemporaryDirectory() as d:
        def build(name):
            exe = str(Path(d) / name)
            subprocess.run(["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", "-o", exe, str(HERE / f"{name}.cpp")], check=True)
            return lambda *args: subprocess.run([exe, *args], capture_output=True, text=True, check=True).stdout.splitlines()
        saved = lambda name: (HERE / "results" / name).read_text(encoding="utf-8").splitlines()
        assert build("repeats")("0", "255", "2048", "12") == saved("rules.csv")
        long73 = build("long73")
        assert long73("12800") == saved("start73.csv")
        assert [r.split(",")[:6][-1] for r in long73("400000")] [1:] == [r["at3"] for r in table("far73.csv")]
    print("C++ で計算し直した分も、保存した表と同じ")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    readme_numbers()
    rule_90()
    rule_73_again()
    rules_again()
    if "--run" in sys.argv:
        rerun()
