"""Reproduce results in a temporary directory, audit gates, re-score expressions."""
import ast
import csv
from functools import lru_cache
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import data

HERE = Path(__file__).resolve().parent


def require(value, why):
    if not value:
        raise ValueError(why)


def recalc(expr, table, x):
    if isinstance(expr, ast.Name):
        return (x >> int(expr.id[1:])) % 2
    if isinstance(expr, ast.Call):
        require(expr.func.id == "g", "unknown gate")
        key = recalc(expr.args[0], table, x) if expr.args else 0
        return int(table[key])
    if isinstance(expr, ast.BinOp):
        a = recalc(expr.left, table, x)
        b = recalc(expr.right, table, x)
        if isinstance(expr.op, ast.BitAnd):
            return min(a,b)
        if isinstance(expr.op, ast.BitOr):
            return max(a,b)
    raise ValueError("unexpected expression")


@lru_cache(None)
def column(formula, table):
    tree = ast.parse(formula, mode="eval").body
    return tuple(recalc(tree,table,x) for x in range(256))


def check(path):
    n = 0
    with path.open(newline="", encoding="utf-8") as f:
        for r in csv.DictReader(f):
            task = r.get('task','xor')
            v, ids = data.split(int(r['seed']))
            true = data.target(v, "xor" if task == "replicate" else task)
            train = ids[:int(r.get("prefix",32))]
            labels = [true[x] for x in train]
            if 'train_ids' in r:
                require(list(map(int,r["train_ids"].split())) == train, r)
                if r["flipped"]:
                    j = train.index(int(r["flipped"]))
                    labels[j] = 1-labels[j]
                require(list(map(int,r["labels"])) == labels,r)
            if not r["formula"]:
                require(not r["correct128"] and not r["exact256"],r)
                continue
            table = r.get("table","10")
            col = column(r["formula"],table)
            if 'trace' in r:
                for step in json.loads(r["trace"]):
                    q = step["query"]
                    require(q in ids[32:128] and q not in train and step["label"]==true[q],r)
                    train.append(q)
                    labels.append(true[q])
            require([col[x] for x in train] == labels,r)
            require((col == true) == bool(int(r["exact256"])),r)
            require(sum(col[x] == true[x] for x in ids[128:]) == int(r["correct128"]),r)
            n += 1
    print("Verified expressions:", path.name, n)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        for cmd in ('run.py','followup.py'):
            subprocess.run([sys.executable,str(HERE/cmd),'--out',tmp],
                           check=True, stdout=subprocess.DEVNULL)
        audit = subprocess.check_output([sys.executable,str(HERE/'check_min.py'),
                                         str(out/'trials.csv')])
        (out/'independent.json').write_bytes(audit)
        expected = HERE/'results'
        files = sorted(p.name for p in expected.iterdir() if p.is_file())
        require(files == sorted(p.name for p in out.iterdir()), "file list changed")
        for name in files:
            actual = (out/name).read_text(encoding='utf-8')
            original = (expected/name).read_text(encoding='utf-8')
            if name.endswith('.json'):
                require(json.loads(actual) == json.loads(original), name)
            else:
                require(actual == original,name)
        for name in ("trials.csv","controls.csv","question.csv"):
            check(out/name)
        print("Reproduction and minimum-table audit passed:",len(files),"files.")


if __name__ == "__main__":
    main()
