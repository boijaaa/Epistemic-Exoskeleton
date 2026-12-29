"""Post-hoc single-error sensitivity and disagreement-query follow-up (at most six rounds)."""
import argparse
import csv
import json
from collections import Counter
from pathlib import Path
import data
import engine
from run import dump, save_csv


def stable(ids, bits):
    cases = []
    log = list(engine.failures(ids, bits, cases))[-1]
    _, g = engine.induce(tuple(log))
    strict = engine.induce(tuple(log), min_arity=1)[1]
    if not g:
        return g, False, strict
    for i in range(len(ids)):
        remaining = tuple(dict.fromkeys(sig for sig, ix in cases if i not in ix))
        if engine.induce(remaining)[1] != g:
            return g, False, strict
    return g, True, strict


def question(index, ids, labels, pool):
    remaining = index.consistent(ids, labels)
    n = remaining.bit_count()
    if n <= 1:
        return n, None
    def split(x):
        positive = (remaining & index.mask[x]).bit_count()
        return min(positive, n-positive)
    q = max(pool, key=split)
    return n, q if split(q) else None


def main(out):
    with (out / "trials.csv").open(encoding="utf-8", newline="") as f:
        trials = [r for r in csv.DictReader(f) if r["prefix"] == "32"]
    audited, inquiries = [], []
    for r in trials:
        seed, task = int(r["seed"]), r["task"]
        if task not in ("xor", "noisy_pair"):
            continue
        ids = list(map(int, r["train_ids"].split()))
        bits = list(map(int, r["labels"]))
        table, ok, strict = stable(ids, bits)
        assert table == r["table"]
        audited.append(dict(seed=seed, task=task, table=table, stable=int(ok), no_nullary=strict))
        if task != "xor":
            continue
        vars_, order = data.split(seed)
        assert ids == order[:32]
        idx = engine.search(table)
        truth = data.target(vars_, task)
        pool = order[32:128]
        n_before = idx.consistent(ids, bits).bit_count()
        trace = []
        answer = idx.fit(ids, bits)
        for _ in range(6):
            n, q = question(idx, ids, bits, pool)
            if q is None:
                break
            pool.remove(q)
            ids.append(q)
            bits.append(truth[q])
            answer = idx.fit(ids, bits)
            trace.append(dict(n=n, query=q, label=truth[q],
                              remaining=idx.consistent(ids,bits).bit_count(),
                              **data.evaluate(answer, truth, order[128:])))
        inquiries.append(dict(seed=seed, before=r["formula"], before_exact=r["exact256"],
                              consistent=n_before, questions=len(trace), trace=json.dumps(trace),
                              **data.evaluate(answer, truth, order[128:])))
    save_csv(out/"stability.csv", audited)
    save_csv(out/"question.csv", inquiries)
    summary = {t: {"induced":sum(bool(r['table']) for r in audited if r["task"]==t),
                   "stable":sum(r['stable'] for r in audited if r["task"]==t),
                   "no_nullary_tables":dict(Counter(r['no_nullary'] or 'none' for r in audited if r["task"]==t))}
               for t in ("xor","noisy_pair")}
    summary["question"] = dict(questions=sum(r["questions"] for r in inquiries),
                               exact256=sum(r["exact256"] for r in inquiries),
                               size_distribution=dict(Counter(r["consistent"] for r in inquiries)))
    dump(out/"followup.json", summary)
    print(summary)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument('--out', default='results', type=Path)
    main(p.parse_args().out)
