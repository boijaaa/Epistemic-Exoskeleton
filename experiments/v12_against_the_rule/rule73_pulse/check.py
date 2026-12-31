"""Check shipped Rule 73 data with Python 3.10+. Optional native replay."""
import argparse
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
NAMES = ("Rule73-Return", "Rule73-Carry", "Rule73-ATLAS", "Rule73-Pulse")


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def archive(name):
    with ZipFile(ROOT / (name + ".zip")) as z:
        paths = set()
        for entry in z.infolist():
            if entry.is_dir():
                continue
            path = Path(entry.filename.removeprefix(name + "/"))
            require(not path.is_absolute() and ".." not in path.parts, path)
            require(path not in paths, path)
            paths.add(path)
            require(z.read(entry) == (ROOT / name / path).read_bytes(), path)
    require(paths, name)
    print(name, len(paths), "files matched", flush=True)


def summary():
    core = ROOT / "Rule73-Pulse" / "core"
    lines = (core / "long.txt").read_text(encoding="utf-8").splitlines()
    require("T 8000000 complete 1597549 last 7999998" in lines, "endpoint")
    require("first 3 7863913" in lines[lines.index("branch B maxGap 54"):], "B3")
    counts = [int(s.split()[-1]) for s in lines if s.startswith("g ")]
    require(sum(counts) == 1_597_549, "interval count")
    data = (core / "rows.txt").read_text(encoding="utf-8").splitlines()
    require(len(data) == 72, "snapshot size")
    for start, t, y, bits in ((0, 55155, "0", "11101111"),
                              (36, 199619, "1", "11101110")):
        require(int(data[start]) == t, "time")
        rows = data[start+1:start+36]
        require(all(len(row) == 31 and set(row) <= set("01") for row in rows), "row")
        require(rows[0][27] == y and rows[2][3:25:3] == bits, "readout")
        require(y != rows[2][24], "carry")
        for i, gap in enumerate((32, 23, 14, 5)):
            trace = "".join(r[6*i+3] for r in rows[2:3+gap])
            require(trace == "1" + "0"*(gap-1) + "1", (t, i))
        require(f"readout {bits} returns 32 23 14 5" in lines, t)
    print("Saved counts and both 32-step examples matched", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="run the four standard checks")
    args = parser.parse_args()
    for name in NAMES:
        archive(name)
    summary()
    if args.replay:
        for name in NAMES:
            print("Running", name, flush=True)
            command = [sys.executable, "-B", "check.py"] if name == NAMES[0] else ["bash", "check.sh"]
            subprocess.run(command, cwd=ROOT / name, check=True)


if __name__ == "__main__":
    main()
