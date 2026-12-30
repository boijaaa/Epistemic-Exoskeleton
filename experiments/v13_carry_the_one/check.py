"""例題 1 問で筆算が全部決まるかを、Lean とは別に計算で確かめる。

    python check.py            調べて、保存済みの表と、README の表と比べる
    python check.py --write    調べて、results/examples.csv を書き直す

調べること
  1. 2〜10 進の足し算。途中式つきの例題(2b² 桁)には、どの場面もちょうど 1 回ずつ出てくる
  2. 2〜10 進の足し算。答えだけの例題(3b² 桁)で答えが合う筆算は、足し算の 1 つだけ。
     左から読む筆算では 1 つも合わない。最後の 1 桁を削ると、別の筆算が残る
  3. 10 進のかけ算。×2〜×9 のそれぞれで、途中式つきの例題と、答えだけの例題。答えだけの例題で答えが合う筆算は、
     本物の 1 つだけ。最後の 1 桁を削ると、別の筆算が残る
  4. 3 進の ×3 を、12 桁と 13 桁で全部。12 桁では 1 問も足りない
  5. 途中式つきで最短の例題の数。式と、1 本ずつ数えた値(2〜6 進)
  6. 黒 1 マスから始めた 256 規則の模様が、何種類に分かれるか。8 マスの輪 00010111 を 1 段だけ見ると、どうか
  7. README にある表が、保存済みの結果と同じ

2 進の足し算を桁数ごとに全部調べるのは exhaustive.c。

例題は、読む順(右端の桁から)に並べて持つ。
Python 3.12、標準ライブラリだけ。15 秒ほど。
"""

import csv
import itertools
import sys
from collections import namedtuple
from math import factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXAMPLES = HERE / "results" / "examples.csv"
EXHAUSTIVE = HERE / "results" / "exhaustive.csv"

# 筆算。states は記憶の種類の数、items は 1 桁ぶんの問題、next と out は (記憶, 1 桁ぶんの問題) から決まる
Method = namedtuple("Method", "states items next out")

# 探して見つけた、答えだけの例題(10 進、読む順)。×2 は by_answer で作れる
FOUND = {
    3: "657878386976043101279436911865346621050332923",
    4: "143013551273339826673388862312660794442058771120809995565476",
    5: "517990033509670998160228247720936112844661848878536433704297735653494521005",
    6: "9204792361955987450135607873352720636539268678478354757113764290299288144401015184148225709",
    7: "28507950106372428494264723371894451093865194811860404197840517619019277033833966467250686224355343689698112",
    8: "157368925181552198322241175922727939640530885676502944093396362404848870058938032078531656170767291390511633993771387355401",
    9: "9238768244422996126019521005177677511674203889834736220779812436681419269090602485443631855083904136105057258056715305894844583599976282709",
}


def addition(b):
    return Method(2, [(x, y) for x in range(b) for y in range(b)],
                  lambda s, p: int(p[0] + p[1] + s >= b), lambda s, p: (p[0] + p[1] + s) % b)


def times(j, b):
    return Method(j, list(range(b)), lambda s, a: (j * a + s) // b, lambda s, a: (j * a + s) % b)


def work(m, word):
    """例題を解く。(各桁を読む前の記憶, 答え, 最後の記憶)"""
    s, before, answer = 0, [], []
    for p in word:
        before.append(s)
        answer.append(m.out(s, p))
        s = m.next(s, p)
    return before, answer, s


# ---- 例題を作る(one_example.lean の byWorking、byAnswer と同じ並べ方) ----

def pieces(m, zero, partner):
    top = partner(zero)
    rest = [p for p in m.items if p not in (zero, top)]
    return top, rest, [partner(p) for p in rest if not m.next(0, p)]


def by_working(m, zero, partner):
    top, rest, stays = pieces(m, zero, partner)
    word = [zero]
    for p in rest:
        word += [p, partner(p)] if m.next(0, p) else [p]
    return word + [top, top] + stays + [zero]


def by_answer(m, zero, partner):
    top, rest, stays = pieces(m, zero, partner)
    word = [zero]
    for p in rest:
        word += [zero, p, partner(p)] if m.next(0, p) else [zero, p]
    return word + [zero, top, top] + stays + [zero, zero]


def round_trip(m):
    """どの場面も 1 回ずつ通って、記憶 0 に戻る道(一筆書き)。途中式つきの例題になる"""
    left = {s: list(m.items) for s in range(m.states)}
    stack, word = [(0, None)], []
    while stack:
        s, _ = stack[-1]
        if left[s]:
            p = left[s].pop()
            stack.append((m.next(s, p), p))
        else:
            word.append(stack.pop()[1])
    return word[::-1][1:]


# ---- 答えだけを見て、合う筆算がいくつあるか ----

def settle(can, rows, states):
    """can[g] は、g に付けられる記憶の名前(ビット)。rows の 1 行には、名前が全部違うはずの g が states 個並ぶ。
    数独と同じやり方で候補を減らす。行きづまったら None"""
    changed = True
    while changed:
        changed = False
        for row in rows:
            for g in row:
                if can[g].bit_count() == 1:
                    for h in row:
                        if h != g and can[h] & can[g]:
                            can[h] &= ~can[g]
                            changed = True
            for name in range(states):
                places = [g for g in row if can[g] >> name & 1]
                if not places:
                    return None
                if len(places) == 1 and can[places[0]] != 1 << name:
                    can[places[0]] = 1 << name
                    changed = True
    return can


def count(can, rows, states, limit):
    can = settle(can, rows, states)
    if can is None:
        return 0
    open_ = [g for g in can if can[g].bit_count() > 1]
    if not open_:
        return 1
    g = min(open_, key=lambda x: can[x].bit_count())
    found = 0
    for name in range(states):
        if can[g] >> name & 1 and found < limit:
            found += count({**can, g: 1 << name}, rows, states, limit - found)
    return found


def fitting(word, answer, states):
    """記憶が states 種類(始めは 0)で、この例題にこの答えを書く筆算の数。0 か 1 か 2(2 つ以上)。
    0 以外の記憶は、名前を付けかえても同じ筆算なので、まとめて 1 つと数える。
    使うのは例題と答えだけ。見えない場面が残って、1 つに決まりようがないときは None。

    同じ 1 桁の問題に違う答えを書いた所は、記憶が違う。
    同じ 1 桁の問題に同じ答えを書いた所は、記憶が同じ(答えが states 種類とも見えているとき)。
    すると場面が同じなので、次の記憶も同じになる。
    """
    seen = {}
    for p, o in zip(word, answer):
        seen.setdefault(p, set()).add(o)
    if any(len(v) > states for v in seen.values()):
        return 0
    if any(len(v) < states for v in seen.values()):
        return None
    spots = list(zip(word, answer))
    group = {s: s for s in spots}

    def find(a):
        while group[a] != a:
            a = group[a]
        return a

    after = {}
    for here, then in zip(spots, spots[1:]):
        if here in after:
            group[find(then)] = find(after[here])
        after.setdefault(here, then)
    if len(after) < len(group):
        return None                      # 最後の桁にしか出てこない場面がある
    rows = [[find((p, o)) for o in sorted(outs)] for p, outs in seen.items()]
    if any(len(set(row)) < states for row in rows):
        return 0                         # 同じ記憶で違う答えを書くことになる
    can = {g: (1 << states) - 1 for row in rows for g in row}
    start = find(spots[0])
    first = next(row for row in rows if start in row)
    for name, g in enumerate([start] + [g for g in first if g != start]):
        can[g] = 1 << name               # 名前の付けかえのぶんを、ここで 1 通りに決める
    return count(can, rows, states, 2)


def only_one(m, word):
    """答えが合う筆算は本物だけか"""
    return fitting(word, work(m, word)[1], m.states) == 1


def shorter_fails(m, word):
    return fitting(word[:-1], work(m, word[:-1])[1], m.states) != 1


def text(digits):
    return "".join(map(str, reversed(digits)))


def check_examples():
    ok, rows = True, []
    for b in range(2, 11):
        m = addition(b)
        partner = lambda p: (b - 1 - p[0], b - 1 - p[1])
        for shown, word in (("working", by_working(m, (0, 0), partner)), ("answer", by_answer(m, (0, 0), partner))):
            before, answer, last = work(m, word)
            a, c, z = (text(x) for x in ([p[0] for p in word], [p[1] for p in word], answer))
            ok &= int(a, b) + int(c, b) == int(z, b) + last * b ** len(word)
            if shown == "working":
                ok &= len(word) == 2 * b * b == len(set(zip(before, word)))
            else:
                ok &= len(word) == 3 * b * b and only_one(m, word) and shorter_fails(m, word)
                ok &= fitting(word[::-1], answer[::-1], 2) == 0
            rows.append({"method": "addition", "base": b, "shown": shown, "digits": len(word), "first": a, "second": c, "answer": z})
    print("足し算の例題 2〜10進", "よし" if ok else "だめ")
    good = True
    for j in range(2, 10):
        m = times(j, 10)
        found = [int(d) for d in FOUND[j]] if j in FOUND else by_answer(m, 0, lambda a: 9 - a)
        for shown, word in (("working", round_trip(m)), ("answer", found)):
            before, answer, last = work(m, word)
            good &= j * int(text(word)) == int(text(answer)) + last * 10 ** len(word)
            if shown == "working":
                good &= len(word) == 10 * j == len(set(zip(before, word)))
            else:
                good &= len(word) >= 15 * j and only_one(m, word) and shorter_fails(m, word)
            rows.append({"method": "multiplication", "base": 10, "shown": shown, "digits": len(word),
                         "first": text(word), "second": j, "answer": text(answer)})
    print("かけ算の例題 10進の×2〜×9", "よし" if good else "だめ")
    return ok and good, rows


def check_times3_base3():
    """3 進の ×3 を全部。どの場面も最後でない桁に出る例題だけを、くわしく調べる"""
    m = times(3, 3)
    counts = {}
    for n in (12, 13):
        hits = 0

        def walk(word, s, seen):
            nonlocal hits
            if len(word) == n:
                hits += seen.bit_count() == 9 and only_one(m, word)
                return
            for a in range(3):
                walk(word + [a], m.next(s, a), seen | (1 << (3 * s + a) if len(word) < n - 1 else 0))

        walk([], 0, 0)
        counts[n] = hits
    ok = counts[12] == 0 and counts[13] > 0
    print(f"3進の×3　12桁 {counts[12]}問、13桁 {counts[13]:,}問", "よし" if ok else "だめ")
    return ok, counts


def shortest(b):
    """途中式つきで最短の例題の数"""
    return b * (b - 1) // 2 * factorial(b * b) * factorial(b * b - 1)


def check_count():
    """記憶 0 と 1 のそれぞれで、残っている「そのまま」と「移る」の本数だけを見て、一筆書きを数える"""
    ok = True
    for b in range(2, 7):
        go = b * (b - 1) // 2
        stay = b * b - go
        memo = {}

        def ways(s, left):
            if not any(left):
                return 1
            if (s, left) not in memo:
                total = 0
                for k, to in ((2 * s, s), (2 * s + 1, 1 - s)):
                    if left[k]:
                        total += left[k] * ways(to, left[:k] + (left[k] - 1,) + left[k + 1:])
                memo[s, left] = total
            return memo[s, left]

        ok &= ways(0, (stay, go, stay, go)) == shortest(b)
    ok &= shortest(2) == 144
    print("最短の例題の数の式 2〜6進", "よし" if ok else "だめ")
    return ok


def check_rules(steps=400):
    """256 規則。黒 1 マスから steps 段の模様を、全部のマスで比べる"""
    width = 2 * steps + 3
    mask = (1 << width) - 1
    patterns, whole = {}, set()
    for rule in range(256):
        row, back, rows, seen = 1 << steps + 1, 0, [], 0
        for _ in range(steps):
            left = row << 1 & mask | back
            right = row >> 1 | back << width - 1
            new = 0
            for k in range(8):
                hit = (left if k & 4 else ~left) & (row if k & 2 else ~row) & (right if k & 1 else ~right) & mask
                if hit:
                    seen |= 1 << k
                if rule >> k & 1:
                    new |= hit
            back = rule >> 7 * back & 1
            row = new
            rows.append(row)
        patterns.setdefault(tuple(rows), []).append(rule)
        if seen == 255:
            whole.add(rule)
    alone = {v[0] for v in patterns.values() if len(v) == 1}
    ring = [0, 0, 0, 1, 0, 1, 1, 1]
    around = [4 * ring[i - 1] + 2 * ring[i] + ring[(i + 1) % 8] for i in range(8)]
    once = len({tuple(rule >> k & 1 for k in around) for rule in range(256)})
    pair = any(v == [222, 254] for v in patterns.values())
    ok = once == 256 and alone == whole and pair
    print(f"黒1マスから{steps}段　256規則は{len(patterns)}種類。1つに決まるのは{len(alone)}規則"
          f"(場面が8つとも出る規則と同じ)。輪 00010111 を1段で{once}種類", "よし" if ok else "だめ")
    return ok, len(patterns), len(alone)


def check_readme(rows, counts, kinds, alone):
    readme = (HERE / "README.md").read_text(encoding="utf-8")
    want = []
    for r in csv.DictReader(EXHAUSTIVE.open()):
        want.append(f"| {r['digits']} | {int(r['problems']):,} | {int(r['with_working']):,} | {int(r['answer_only']):,} | "
                    f"{int(r['answer_only_any_direction']):,} |")
    for r in rows:
        if r["method"] == "multiplication" and r["shown"] == "answer":
            j = r["second"]
            want.append(f"| ×{j} | {10 * j} | {15 * j} | {r['digits']} |")
    small = next(r for r in rows if r["base"] == 2 and r["shown"] == "answer")
    want += [small["first"], small["second"], small["answer"], f"13桁では{counts[13]:,}問", f"{kinds}種類", f"{alone}規則"]
    missing = [x for x in want if x not in readme]
    print("README の数と一致" if not missing else f"README にない: {missing}")
    return not missing


def main():
    ok, rows = check_examples()
    good, counts = check_times3_base3()
    ok &= good
    ok &= check_count()
    good, kinds, alone = check_rules()
    ok &= good
    if "--write" in sys.argv:
        with EXAMPLES.open("w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
            w.writeheader()
            w.writerows(rows)
    else:
        same = list(csv.DictReader(EXAMPLES.open())) == [{k: str(v) for k, v in r.items()} for r in rows]
        print("保存済みの例題と一致" if same else "保存済みの例題と一致しない")
        ok &= same and check_readme(rows, counts, kinds, alone)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
