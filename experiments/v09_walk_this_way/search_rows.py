"""黒1マスから始めた256規則の行が、どの段でも同じ型で伸びるかを探して証明する。

型 = u0 v1^s u1 v2^s u2 ... vk^s uk  (行がp段進むごとに、語 v1..vk が1回ずつ差し込まれる)

    python search_rows.py                 results/rules.csv を作る
    python search_rows.py --check         作り直して、保存済みの表と Lean の一覧に一致するか調べる
    python search_rows.py --aion FOLDER   質問の選び方を Aion-Kairos のものに替えて、結果を比べる

Python 3.12、標準ライブラリだけ。
"""
import csv
import importlib.util
import io
import random
import re
import sys
from functools import lru_cache
from pathlib import Path
from statistics import mean

HERE = Path(__file__).resolve().parent
TABLE = HERE / "results" / "rules.csv"
PMAX = 24  # 調べる周期の上限
SEVEN = (57, 62, 99, 109, 118, 131, 145)  # OEISで証明が見当たらなかった規則 (規則3と22を除く)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# 規則と行

def rule(R, l, c, r):
    return R >> (4 * l + 2 * c + r) & 1


def out(R, q, w):
    """左から読んで1マスずつ書く。状態qは直前の2マス。"""
    a, b = q
    o = []
    for ch in w:
        c = int(ch)
        o.append(str(rule(R, a, b, c)))
        a, b = b, c
    return "".join(o), (a, b)


@lru_cache(None)
def rows(R, n=400):
    """0段目からn段目までの (行, 外側のマスの状態)。"""
    w, b, table = "1", 0, []
    for _ in range(n + 1):
        table.append((w, b))
        w = out(R, (b, b), w + str(b) * 2)[0]
        b = rule(R, b, b, b)
    return table


# 型の在庫

def word(shape, s):
    u0, blocks = shape
    return u0 + "".join(v * s + u for v, u in blocks)


def limit(R, t0, p):
    """t0段目から始まる周期pの型が存在しない証拠。あるなら、黒マスは1周期ごとに同じ数だけ増える。"""
    c = [rows(R)[t0 + p * s][0].count("1") for s in range(4)]
    return any(c[i + 2] - c[i + 1] != c[i + 1] - c[i] for i in range(2))


@lru_cache(None)
def stock(R, t0, p, cap=200000):
    """t0段目の行に語を差し込んでt0+p段目の行にする方法を、全部並べる。"""
    A, B = rows(R)[t0][0], rows(R)[t0 + p][0]
    need, na, found = len(B) - len(A), len(A), []

    def rec(i, j, ins):
        if len(found) >= cap:
            return
        while i < na and A[i] == B[j]:
            i += 1
            j += 1
        left = need - (j - i)
        if i == na:
            found.append(ins + ((na, B[j:]),) if left else ins)
            return
        for l in range(1, left + 1):
            if A[i] == B[j + l]:
                rec(i, j + l, ins + ((i, B[j:j + l]),))

    rec(0, 0, ())
    shapes = []
    for ins in found:
        cuts = [0] + [i for i, _ in ins] + [na]
        u = [A[a:b] for a, b in zip(cuts, cuts[1:])]
        shapes.append((u[0], tuple((v, u[k + 1]) for k, (_, v) in enumerate(ins))))
    return shapes


# 証明の検査。使うのは規則、始めの1行、型だけ

def image(R, b, shape):
    """規則を1回かけた後の型。全部のsについて同時に正しい。言えないときはNone。"""
    u0, blocks = shape
    o0, q = out(R, (b, b), u0)
    res = []
    for i, (v, u) in enumerate(blocks):
        ov, q2 = out(R, q, v)
        if q2 != q:
            return None
        ou, q = out(R, q, u + (str(b) * 2 if i == len(blocks) - 1 else ""))
        res.append((ov, ou))
    return (o0, tuple(res)) if blocks else (o0 + out(R, q, str(b) * 2)[0], ())


def grow(shape):
    """sを1増やした型。"""
    u0, blocks = shape
    vs = [v for v, _ in blocks] + [""]
    return u0 + vs[0], tuple((v, u + vs[i + 1]) for i, (v, u) in enumerate(blocks))


def same(a, b):
    """2つの型が全部のsで同じ語か。 (cV)^s c U = c (Vc)^s U を使い、繰り返しを右へずらして比べる。"""
    (x, ax), (y, bx) = a, b
    if len(ax) != len(bx):
        return False
    for (v, u), (w, z) in zip(ax, bx):
        while len(x) < len(y):
            if not u or not v or u[0] != v[0]:
                return False
            x, v, u = x + v[0], v[1:] + v[0], u[1:]
        if x != y or v != w:
            return False
        x, y = u, z
    return x == y


def prove(R, T, p, shape):
    """通れば、T+p*s段目の行は全部のsで型のとおり (帰納法)。Leanのファイルの shapesOf と同じ検査。"""
    w, b = rows(R)[T]
    if w != word(shape, 0):
        return False
    cur, bg = shape, b
    for _ in range(p):
        cur, bg = image(R, bg, cur), rule(R, bg, bg, bg)
        if cur is None:
            return False
    return bg == b and same(cur, grow(shape))


def prove_later(R, t0, p, shape):
    """境目の影響が届かない段まで進めてから検査する。"""
    m = -(-2 * p // min((len(v) for v, _ in shape[1]), default=1))
    for _ in range(m):
        shape = grow(shape)
    return prove(R, t0 + p * m, p, shape)


def smallest(R, p):
    """証明が通る、いちばん早い段とその型。"""
    for T in range(80):
        for shape in stock(R, T, p):
            if all(word(shape, k) == rows(R)[T + k * p][0] for k in (2, 3)) and prove(R, T, p, shape):
                return T, shape


# 質問の選び方

def votes_of(R, t0, p, shapes):
    """マスごとに「ここは黒」と予想する候補の集合。v0.3 の在庫、Aion-Kairos v0.6 と同じ持ち方。"""
    preds = [word(s, 2) + word(s, 3) for s in shapes]
    truth = rows(R)[t0 + 2 * p][0] + rows(R)[t0 + 3 * p][0]
    return [int("".join(q[i] for q in reversed(preds)), 2) for i in range(len(truth))], truth


def narrow(left, vote, answer):
    return left & (vote if answer == "1" else ~vote)


def ask(pick, votes, truth, size):
    """予想がいちばん割れるマスを1つずつ見る。どのマスでも割れなくなったら終わり。"""
    left, asked = (1 << size) - 1, []
    while len(asked) < len(votes):
        q = pick(left, asked, votes)
        yes = (left & votes[q]).bit_count()
        if yes in (0, left.bit_count()):
            break
        asked.append(q)
        left = narrow(left, votes[q], truth[q])
    return left, asked


def ask_in_order(votes, truth, size, order, goal):
    left, n = (1 << size) - 1, 0
    for q in order:
        if left == goal:
            break
        n += 1
        left = narrow(left, votes[q], truth[q])
    return n


def pick_epistemic():
    v03 = load("v03_pattern_stock", HERE.parent / "v03_pattern_stock" / "run.py")
    v03.DOWN = v03.UP = [0] * 2000  # 単調性の反例を探すための表。ここでは使わないので空にする
    return lambda left, asked, votes: v03.choose(
        "stock3", [q for q in range(len(votes)) if q not in asked], len(asked), 0, 0, left, votes)


def pick_aion(folder):
    bits = load("aion_bits", Path(folder) / "v0.6/questions/bits.py")

    def pick(left, asked, votes):
        bits.M, bits.Q = votes, range(len(votes))
        return bits.choose(left, 0, (True, True), asked)
    return pick


# 全体

def trials(R, count=None):
    """調べる周期と始まりの段。型が存在しないと分かった周期は飛ばす。"""
    for p in range(1, PMAX + 1):
        for t0 in (2 * p + 8, 2 * p + 20, 4 * p + 40):
            skip = limit(R, t0, p)
            if count is not None:
                count[skip] += 1
            if skip:
                break
            yield p, t0


def solve(pick, R, count=None):
    """候補を全部持ち、割れるマスを聞き、残ったものを証明にかける。"""
    for p, t0 in trials(R, count):
        shapes = stock(R, t0, p)
        if not shapes:
            continue
        votes, truth = votes_of(R, t0, p, shapes)
        left, asked = ask(pick, votes, truth, len(shapes))
        for i, shape in enumerate(shapes):
            if left >> i & 1 and word(shape, 2) + word(shape, 3) == truth and prove_later(R, t0, p, shape):
                return p, len(shapes), left, asked, votes, truth
    return None


def one_guess(R, pmax):
    """対照。2行に合う型のうち、最初に見つけた1つだけを証明にかける。"""
    for p, t0 in trials(R):
        if p > pmax:
            return False
        shapes = stock(R, t0, p)
        if shapes and prove_later(R, t0, p, shapes[0]):
            return True
    return False


def pattern(shape):
    return " ".join(x for x in [shape[0]] + [y for v, u in shape[1] for y in (f"({v})^s", u)] if x)


def build(pick):
    count = {True: 0, False: 0}
    found = {R: solve(pick, R, count) for R in range(256)}
    pmax = max(f[0] for f in found.values() if f)
    lines = []
    for R, f in found.items():
        if not f:
            lines.append([R, 0] + [""] * 8)
            continue
        p, size, left, asked, votes, truth = f
        n, rng = len(votes), random.Random(R)
        shuffled = mean(ask_in_order(votes, truth, size, rng.sample(range(n), n), left) for _ in range(100))
        reading = ask_in_order(votes, truth, size, range(n), left)
        T, shape = smallest(R, p)
        lines.append([R, 1, p, T, pattern(shape), size, len(asked), f"{shuffled:.2f}", reading, int(one_guess(R, pmax))])
    head = "rule proved period start pattern candidates asked random100 in_order one_guess".split()
    buffer = io.StringIO()
    writer = csv.writer(buffer, lineterminator="\n")
    writer.writerows([head] + lines)
    return buffer.getvalue(), count


def summary(text, count):
    data = list(csv.DictReader(io.StringIO(text)))
    ok = [r for r in data if r["proved"] == "1"]
    seven = [r for r in ok if int(r["rule"]) in SEVEN]
    print(f"証明できた規則 {len(ok)} / 256")
    print(f"  2行に合う型を1つに決め打ち {sum(r['one_guess'] == '1' for r in ok)}"
          f"、うち7規則は {sum(r['one_guess'] == '1' for r in seven)} / 7")
    print(f"  候補を全部持つ             {len(ok)}、うち7規則は {len(seven)} / 7")
    print(f"調べる前に外した周期 {count[True]} / {sum(count.values())}")
    print("規則 周期 候補 割れるマス 無作為 左から順")
    for r in seven:
        print(*(r[k] for k in ("rule", "period", "candidates", "asked", "random100", "in_order")))
    print("平均", *(f"{mean(float(r[k]) for r in seven):.1f}" for k in ("asked", "random100", "in_order")))
    top = sorted(ok, key=lambda r: -int(r["candidates"]))
    print("候補の多い順", *(f"{r['rule']}({r['candidates']})" for r in top[:8]))


def lean_catalogue():
    text = (HERE / "oeis_empirical_15.lean").read_text(encoding="utf-8")
    entry = re.compile(r'^  \((\d+), (\d+), (\d+), shape "([01]*)" \[(.*)\]\)', re.M)
    return {int(R): (int(p), int(T), pattern((u, tuple(re.findall(r'\("([01]*)", "([01]*)"\)', bs)))))
            for R, p, T, u, bs in entry.findall(text)}


def main(args):
    text, count = build(pick_aion(args[1]) if args[:1] == ["--aion"] else pick_epistemic())
    summary(text, count)
    if not args:
        TABLE.parent.mkdir(exist_ok=True)
        TABLE.write_text(text, encoding="utf-8", newline="\n")
        return
    if TABLE.read_text(encoding="utf-8") != text:
        raise SystemExit("保存済みの表と一致しない")
    data = {int(r["rule"]): (int(r["period"]), int(r["start"]), r["pattern"])
            for r in csv.DictReader(io.StringIO(text)) if r["proved"] == "1"}
    if data != lean_catalogue():
        raise SystemExit("Lean の一覧と一致しない")
    print("保存済みの表、Lean の一覧と一致")


if __name__ == "__main__":
    main(sys.argv[1:])
