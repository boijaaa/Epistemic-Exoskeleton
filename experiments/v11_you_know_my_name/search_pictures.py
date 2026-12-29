"""v0.9 で型が見つからなかった37規則の模様を、縮める見方と、前の段の写しで調べ直す。

縮める見方 = 何段ごと・何マスごとに飛ばして見る。出てくる形が有限個なら、どの段のどのマスの色も表で決まる。
前の段の写し = 行を、前の段の行をずらしたもので覆う。

    python search_pictures.py           results/ を作る
    python search_pictures.py --check   作り直して、保存済みの表と Lean の一覧に一致するか調べる

Python 3.12、標準ライブラリだけ。
"""
import csv
import io
import random
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
V09 = HERE.parent / "v09_walk_this_way"
LEAN = HERE / "remaining_28.lean"
# 縮める見方の在庫 (何段ごと, 何マスごと, 1段で枠を何マス動かすか)。小さい縮め方から順に試す
VIEWS = sorted(((p, q, c) for p in (2, 3, 4) for q in (2, 3, 4) for c in (0, 1, -1)),
               key=lambda v: (v[0] * v[1], v[0], abs(v[2]), -v[2]))
WINDOWS = (6, 8, 12)  # 形を見分ける窓の大きさ
SHAPES = 100          # 形がこれより多く出たら、その見方は打ち切る
STEPS = 8200          # 見る段の上限
ROW, BACK = 4000, 240  # 写しを探す行と、何段前まで見るか


# 規則と行

def rule(R, l, c, r):
    return R >> (4 * l + 2 * c + r) & 1


class Picture:
    """黒1マスから始めた模様。行は1つの数で持ち、必要になった段まで計算する。"""

    def __init__(self, R):
        self.R, self.table, self.texts = R, [(1, 0)], {}

    def row(self, t):
        """t段目の -t から t までのマス (いちばん下の桁が左端) と、外側のマスの色。"""
        while len(self.table) <= t:
            (w, b), width = self.table[-1], 2 * len(self.table) + 1
            full = (1 << width) - 1
            c = w << 1 | b | b << (width - 1)
            near = [(full ^ v, v) for v in ((c << 1 | b) & full, c, c >> 1 | b << (width - 1))]
            new = 0
            for k in range(8):
                if self.R >> k & 1:
                    new |= near[0][k >> 2] & near[1][k >> 1 & 1] & near[2][k & 1]
            self.table.append((new, rule(self.R, b, b, b)))
        return self.table[t]

    def cell(self, t, x):
        w, b = self.row(t)
        return b if abs(x) > t else w >> (x + t) & 1

    def cells(self, t, x, step, n):
        """t段目の x, x+step, ... の n マス。"""
        if t >= STEPS:
            raise ValueError("段が足りない")
        w, b = self.row(t)
        if t not in self.texts:
            self.texts[t] = format(w, f"0{2 * t + 1}b")[::-1]
        text, i = self.texts[t], x + t
        if i >= 0 and i + step * (n - 1) <= 2 * t:
            return text[i:i + step * (n - 1) + 1:step]
        return "".join(text[k] if 0 <= k <= 2 * t else str(b) for k in range(i, i + step * n, step))


# 縮める見方。形 (k, i, j) = p^k 段ごと、q^k マスごとに、段 i、マス j から見た模様

def window(pic, view, size, k, i, j):
    p, q, c = view
    a, b = p ** k, q ** k
    return "".join(pic.cells(i + a * r, c * (i + a * r) + j - b * size, b, 2 * size) for r in range(size))


def learn(pic, view, size):
    """出てくる形に番号を付けて、1段階縮めるとどの形に移るかの表を作る。打ち切ったら None。"""
    p, q, c = view
    number, found, table = {window(pic, view, size, 0, 0, 0): 0}, [(0, 0, 0)], []
    while len(table) < len(found):
        k, i, j = found[len(table)]
        line = []
        for a in range(p):
            for b in range(q):
                shape = (k + 1, i + p ** k * a, j + q ** k * b)
                w = window(pic, view, size, *shape)
                if w not in number:
                    if len(found) == SHAPES:
                        return None
                    number[w] = len(found)
                    found.append(shape)
                line.append(number[w])
        table.append(line)
    ends = [(pic.cell(i, c * i + j - q ** k), pic.cell(i, c * i + j)) for k, i, j in found]
    return table, ends


def read(view, book, s, t, y):
    """段 t を p 進数、横 y を q 進数で1桁ずつ読みながら、表で形を移っていく。"""
    (p, q, _), (table, ends) = view, book
    while t or y not in (0, -1):
        s, t, y = table[s][t % p * q + y % q], t // p, y // q
    return ends[s][y + 1]


def prove(R, view, book):
    """通れば、どの段のどのマスも表のとおり。Lean のファイルの check と同じ検査。

    隣り合う4マス (次の段のマスと、その上の3マス) の形の組は有限個しかない。
    始めの組から行き着く組を全部たどり、どれも規則どおりなら、全部の段で規則どおりになる。
    """
    (p, q, c), (table, ends) = view, book
    if any(ends[line[0]][1] != e[1] or ends[line[q - 1]][0] != e[0] for line, e in zip(table, ends)):
        return 0
    seen, todo = {(0, 1)}, [(0, 1)]  # 0段目は黒1マス
    while todo:
        s, black = todo.pop()
        if ends[s] != (0, black):
            return 0
        for j in range(q):
            new = table[s][j], black * (j == 0)
            if new not in seen:
                seen.add(new)
                todo.append(new)
    start = (0, 1, 1 - c), (0, 0, 0), (0, 0, 1), (0, 0, 2)  # (形, 段のずれ, 横のずれ)
    seen, todo = {start}, [start]
    while todo:
        group = todo.pop()
        for y in (-1, 0):
            new, l, m, r = (read(view, book, s, a, y + b) for s, a, b in group)
            if new != rule(R, l, m, r):
                return 0
        for i in range(p):
            for j in range(q):
                new = tuple((table[s][(i + a) % p * q + (j + b) % q], (i + a) // p, (j + b) // q) for s, a, b in group)
                if new not in seen:
                    seen.add(new)
                    todo.append(new)
    return len(seen)


def zoom(pic, view):
    """この見方で表を作って証明にかける。(表, 組の数) か、だめだった理由を返す。"""
    for size in WINDOWS:
        try:
            book = learn(pic, view, size)
        except ValueError:
            return None, "段が足りない"
        if book is None:
            return None, "形が多すぎる"
        groups = prove(pic.R, view, book)
        if groups:
            return book, groups
    return None, "証明に通らない"


def growth(pic, view, depth=8, size=8):
    """1段階縮めるごとに、初めて見る形がいくつ出るか。"""
    p, q, _ = view
    seen, now, counts = {window(pic, view, size, 0, 0, 0)}, [(0, 0)], [1]
    for k in range(depth):
        new = []
        for i, j in now:
            for a in range(p):
                for b in range(q):
                    shape = i + p ** k * a, j + q ** k * b
                    w = window(pic, view, size, k + 1, *shape)
                    if w not in seen:
                        seen.add(w)
                        new.append(shape)
        now = new
        counts.append(len(new))
        if not new:
            break
    return counts


# 前の段の写し。(P, D) = P段前の行を右へDマスずらしたもの

def differ(pic, t, P, D, base):
    """t段目の行と写しが違うマス。ビット i がマス i - base。"""
    def wide(s, shift):
        w, b = pic.row(s)
        low = base - s + shift
        return w << low | ((1 << low) - 1 | -1 << (low + 2 * s + 1)) * b
    return wide(t, 0) ^ wide(t - P, D)


def first_bit(d, start):
    """start より右で最初に違うマス。なければ None。"""
    d >>= start
    return start + (d & -d).bit_length() - 1 if d else None


def cover(pic, t=ROW, back=BACK):
    """行を左端から、いちばん遠くまで合う写しで順に覆う。(写しの並び, 始まりの段) か、進めなくなったら None。"""
    base, end, copies = t + back + 1, 0, []
    options = [(P, D, differ(pic, t, P, D, base)) for P in range(1, back + 1) for D in range(-P, P + 1)]
    while True:
        reach = [(first_bit(d, max(end - 3, 0)), P, D) for P, D, d in options]  # 前の写しと3マス重ねる
        last = [(P, D) for r, P, D in reach if r is None]
        if last:  # 右端まで届いた。候補がいくつもあれば、いちばん早い段から成り立つものを選ぶ
            start, P, D = min((settles(pic, copies + [c], t), *c) for c in last)
            return copies + [(P, D)], start
        far_end, P, D = max(reach, key=lambda r: r[0])
        if far_end - end < 64:  # 偶然の一致より長く進めなければ終わり
            return None
        end = far_end
        copies.append((P, D))


def settles(pic, copies, t=ROW):
    """写しの並びだけで行が覆える状態が、t段目まで途切れず続く、いちばん早い段。"""
    base = t + BACK + 1
    while t >= BACK:
        end = 0
        for P, D in copies:
            end = first_bit(differ(pic, t, P, D, base), max(end - 3, 0))
            if end is None:
                break
        if end is not None:
            break
        t -= 1
    return t + 1


# 規則110の仲間。Lean で証明した式

SETTLED = {110: 1, 137: 1, 124: -1, 193: -1}  # 模様が伸びる向き (1 は左)


def copied(R, t, x):
    """3100段目から先のマスが、どの段のどのマスの写しか。"""
    s = SETTLED[R]
    u = 71 * s * x + 6 * t
    if u >= 13500:
        return t - 240, x
    if u <= 8500:
        return t - 32, x + 32 * s
    return t - 213, x + 18 * s


def far(R, t, x):
    """copied を必要なだけくり返す。同じ写しが続く分は、割り算で一度に戻る。"""
    s = SETTLED[R]
    while t >= 3100:
        u = 71 * s * x + 6 * t
        if u >= 13500:
            n, P, D = min((u - 13500) // 1440, (t - 3100) // 240) + 1, 240, 0
        elif u <= 8500:
            n, P, D = min((8500 - u) // 2080, (t - 3100) // 32) + 1, 32, 32
        else:
            n, P, D = (t - 3100) // 213 + 1, 213, 18
        t, x = t - P * n, x + D * n * s
    return t, x


# 全体

def unsolved():
    with open(V09 / "results" / "rules.csv", encoding="utf-8") as f:
        return [int(r["rule"]) for r in csv.DictReader(f) if r["proved"] == "0"]


def same_picture(a, b):
    """b が a の裏返し・白黒反転・少しのずれで重なるなら、その組み合わせ。2段目から60段目までで比べる。"""
    for turn in (1, -1):
        for negative in (0, 1):
            for dt in (0, 1, -1):
                for dx in (0, 1, -1):
                    if all(b.cell(t, x) == a.cell(t + dt, turn * x + dx) ^ negative
                           for t in range(2, 61) for x in range(-t - 2, t + 3)):
                        return "左右反転" * (turn < 0) + "白黒反転" * negative or "同じ"
    return None


def build():
    pics = {R: Picture(R) for R in unsolved()}
    lines, books, tried, faces = [], {}, {}, []
    for R, pic in pics.items():
        face = next(((a, how) for a in faces if (how := same_picture(pics[a], pic))), None)
        if face is None:
            faces.append(R)
            face = R, "同じ"
        tried[R] = {view: zoom(pic, view) for view in VIEWS}
        view = next((v for v in VIEWS if tried[R][v][0]), None)
        if view:
            book, groups = tried[R][view]
            books[R] = view, book
            good = sum(b is not None for b, _ in tried[R].values())
            lines.append([R, *face, "zoom", *view, len(book[0]), groups, good, "", ""])
            continue
        found = cover(pic)
        lines.append([R, *face, "copies" if found else "none"] + [""] * 6
                     + ([" ".join(f"{P}:{D:+d}" for P, D in found[0]), found[1]] if found else ["", ""]))
    head = "rule picture relation type steps cells slide shapes groups views copies start".split()
    rules = text_of([head] + lines)
    plain, moving = (2, 2, 0), (4, 2, 1)
    grown = [[R, *view, *growth(pics[R], view)] for R, view in
             [(90, plain), (22, plain), (126, plain), (225, moving), (30, plain), (45, plain), (73, plain), (75, plain)]]
    shapes = text_of([["rule", "steps", "cells", "slide"] + [f"zoom{k}" for k in range(9)]]
                     + [g + [""] * (13 - len(g)) for g in grown])
    return pics, books, tried, rules, shapes


def text_of(lines):
    buffer = io.StringIO()
    csv.writer(buffer, lineterminator="\n").writerows(lines)
    return buffer.getvalue()


def inspect(pics, books):
    """表と写しの式を、規則どおりに計算した模様と見比べる。"""
    rng = random.Random(0)
    for R, (view, book) in books.items():
        for t, x in [(t, x) for t in range(130) for x in range(-t - 2, t + 3)] + \
                [(t := rng.randrange(4000), rng.randrange(-t - 2, t + 3)) for _ in range(3000)]:
            assert read(view, book, 0, t, x - view[2] * t) == pics[R].cell(t, x), (R, t, x)
    for R in SETTLED:
        for t in range(3100, 3600):
            for x in range(-t - 2, t + 3):
                assert pics[R].cell(t, x) == pics[R].cell(*copied(R, t, x)), (R, t, x)
        for _ in range(3000):
            t = rng.randrange(3100, STEPS)
            x = rng.randrange(-t - 2, t + 3)
            assert pics[R].cell(t, x) == pics[R].cell(*far(R, t, x)), (R, t, x)


def long_period(P=34080, start=3100, n=3000):
    """規則110の黒マスの数が、P段ごとに同じ数だけ増えるか。"""
    w, counts = 1, []
    for t in range(start + 2 * P + n):
        counts.append(w.bit_count())
        w = (w | w << 1) ^ (w >> 1 & w & w << 1)
    return all(counts[t + 2 * P] - counts[t + P] == counts[t + P] - counts[t] for t in range(start, start + n))


def summary(tried, rules, shapes):
    data = list(csv.DictReader(io.StringIO(rules)))
    kind = {k: [r for r in data if r["type"] == k] for k in ("zoom", "copies", "none")}
    print(f"残っていた規則 {len(data)}、裏返しと白黒反転をまとめた絵 {len({r['picture'] for r in data})} 枚")
    print(f"  2段ごと・2マスごとに縮める見方だけ {sum(t[(2, 2, 0)][0] is not None for t in tried.values())}")
    print(f"  縮める見方 {len(VIEWS)} 通り             {len(kind['zoom'])}")
    print(f"  前の段の写しも使う               {len(kind['zoom']) + len(kind['copies'])}")
    for name in ("zoom", "copies", "none"):
        faces = {}
        for r in kind[name]:
            faces.setdefault(r["picture"], []).append(r["rule"])
        print(f"{name}  {len(kind[name])}規則 {len(faces)}枚", *("[" + " ".join(f) + "]" for f in faces.values()))
    print("形の数", *(f"{r['rule']}:{r['shapes']}" for r in kind["zoom"]))
    print("証明できた見方が1通りだけの規則", *(r["rule"] for r in kind["zoom"] if r["views"] == "1"))
    for r in kind["zoom"]:
        if r["views"] == "1":
            print(f"  {r['rule']} を2段ごと・2マスごとに縮めると:", tried[int(r["rule"])][(2, 2, 0)][1])
    for r in kind["none"]:
        print(f"  {r['rule']}:", {why for _, why in tried[int(r["rule"])].values()})
    for r in kind["copies"]:
        print(f"  {r['rule']}: 写し {r['copies']}、{r['start']}段目から")
    print(shapes, end="")


def googol(pics, books, n=24):
    """順に計算しては届かない、10の100乗より1つ手前の段。"""
    t = 10 ** 100 - 1
    view, book = books[150]
    draw = lambda cells: "".join("□■"[c] for c in cells)
    print("10の100乗-1段目　規則150 中央から右へ", draw(read(view, book, 0, t, x) for x in range(n)))
    print("　　　　　　　　　規則110 右端から左へ", draw(pics[110].cell(*far(110, t, -d)) for d in range(n)))


def lean_catalogue():
    text = LEAN.read_text(encoding="utf-8")
    listed = re.search(r"def catalogue : List Zoom := \[(.*?)\]", text, re.S).group(1).split(",")
    out = {}
    for name in listed:
        entry = rf"^def {name.strip()} : Zoom := ⟨(\d+), (\d+), (-?\d+), \[\n(.*?)\]⟩\n"
        R, p, c, rows = re.search(entry, text, re.S | re.M).groups()
        lines = re.findall(r"⟨\[([\d, ]*)\], (true|false), (true|false)⟩", rows)
        out[int(R)] = (int(p), 2, int(c)), ([[int(n) for n in a.split(",")] for a, _, _ in lines],
                                            [(int(l == "true"), int(r == "true")) for _, l, r in lines])
    return out


def same_definitions():
    """規則と模様の定義が v0.9 の Lean のファイルと同じ文か。"""
    def pick(path):
        text = path.read_text(encoding="utf-8")
        return [re.search(p, text, re.S | re.M).group(0) for p in (r"^def rule .*?$", r"^def cell .*?\n\n")]
    return pick(LEAN) == pick(V09 / "oeis_empirical_15.lean")


def main(args):
    pics, books, tried, rules, shapes = build()
    summary(tried, rules, shapes)
    inspect(pics, books)
    print("表と写しの式は、計算した模様と一致")
    assert long_period()
    print("規則110の黒マスの数は、34080段ごとに同じ数だけ増える")
    googol(pics, books)
    out = {HERE / "results" / "rules.csv": rules, HERE / "results" / "new_shapes.csv": shapes}
    if not args:
        for path, text in out.items():
            path.parent.mkdir(exist_ok=True)
            path.write_text(text, encoding="utf-8", newline="\n")
        return
    if any(path.read_text(encoding="utf-8") != text for path, text in out.items()):
        raise SystemExit("保存済みの表と一致しない")
    if books != lean_catalogue():
        raise SystemExit("Lean の一覧と一致しない")
    if not same_definitions():
        raise SystemExit("定義が v0.9 と違う")
    print("保存済みの表、Lean の一覧と一致。規則と模様の定義は v0.9 と同じ文")


if __name__ == "__main__":
    main(sys.argv[1:])
