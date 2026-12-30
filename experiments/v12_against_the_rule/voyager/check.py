"""保存した表と、40回でもとに戻る模様を確かめる。Python 3.10 以上の標準ライブラリだけ。

    python -B check.py            表と模様を検査する(数秒)
    python -B check.py --run      C++ コンパイラがあれば、39回までの表も計算し直す(1分ほど)
"""
import csv, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
WALL = "#.......#.#.###.."          # 壁の先頭から右の17マス

def step(row):
    """規則73を1段。両端の1マスずつは決まらないので落とす"""
    return [73 >> (4 * a + 2 * b + c) & 1 for a, b, c in zip(row, row[1:], row[2:])]

def bits(text):
    return [int(c == "#") for c in text]

def pattern(name, width):
    """左の端の外にある3マスをうまく選べば、7段後が次の行になる。40行でもとに戻る"""
    rows = [bits(x) for x in (HERE / "results" / name).read_text(encoding="utf-8").split()]
    assert len(rows) == 40 and len({tuple(r) for r in rows}) == 40 and {len(r) for r in rows} == {width}
    for i, row in enumerate(rows):
        found = False
        for q in range(8):
            now = [q >> 2 & 1, q >> 1 & 1, q & 1] + row + bits(WALL)
            assert len(now) == width + 20
            for _ in range(7):
                now = step(now)
            found |= now[:width] == rows[(i + 1) % 40]
        assert found, i
        # 奇数番目のマスが黒なら、両どなりも黒(wall73.lean の odd_cells)。壁の先頭は偶数番目
        assert all(row[j] == 0 or row[j - 1] == row[j + 1] == 1 for j in range(1, width - 1, 2)) and (row[-1] == 0 or row[-2] == 1)
    print(f"40回でもとに戻る、幅{width}マスの模様: 40行とも規則73のとおり")
    return [r[-200:] for r in rows]

def table(name):
    with open(HERE / "results" / name, encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))

def tables():
    a, b = table("strip39.csv"), table("strip40.csv")
    assert a[-1]["width"] == "936" and a[-1]["retained"] == "0" and a[-1]["shortest"] == "none"
    assert b[-1]["width"] == "1896" and int(b[-1]["retained"]) > 0 and b[-1]["shortest"] == "40"
    with open(HERE.parent / "classification/wall73.csv", encoding="utf-8", newline="") as f:
        old = {r["width"]: r for r in csv.DictReader(f)}
    # 32回までの表より多くの窓を残しているはず
    assert all(int(r["candidates"]) >= int(old[r["width"]]["candidates"]) for r in a if r["width"] in old)
    d = table("deep40.csv")
    assert [int(r["width"]) for r in d] == list(range(200, 8034, 2))
    assert d[-1]["retained"] == d[-1]["branches"] == "0" and all(int(r["branches"]) > 0 for r in d[:-1])
    # 39回以下が消えたあと(幅936から)は、2つのプログラムの窓の数が同じはず。strip40 の `-` の幅は残しすぎなので比べない
    e = {r["width"]: r["retained"] for r in d}
    both = [r for r in b if int(r["width"]) >= 936 and r["shortest"] != "-"]
    assert len(both) == 121 and all(e[r["width"]] == r["retained"] for r in both)
    print("39回まで: 幅936で1つも残らない。40回: 幅8030まで続き、幅8032で1つも残らない")

def rerun():
    with tempfile.TemporaryDirectory() as d:
        exe = str(Path(d) / "strip")
        subprocess.run(["g++", "-O3", "-std=c++17", "-o", exe, str(HERE / "strip.cpp")], check=True)
        out = subprocess.run([exe, "39"], capture_output=True, text=True, check=True).stdout
        assert out.split() == (HERE / "results/strip39.csv").read_text(encoding="utf-8").split()
        # 32回までなら、wall73.py が消し終えた幅498で同じように終わる
        last = subprocess.run([exe, "32"], capture_output=True, text=True, check=True).stdout.split()[-1]
        assert last == "498,106,0,none", last
    print("39回までの表を計算し直して一致。32回までは wall73.py と同じ幅498で消える")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert pattern("pattern40.txt", 1000) == pattern("pattern8030.txt", 8030)   # 壁に近い200マスは同じ
    tables()
    if "--run" in sys.argv:
        rerun()
