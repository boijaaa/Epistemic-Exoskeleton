"""Reproduce the experiment using only the Python 3.12 standard library."""
from collections import Counter, defaultdict
from pathlib import Path
from statistics import median
from itertools import product
import argparse
import csv
import json
import random
import data
import engine

BASE_TASKS = ("xor", "single", "pair", "nested", "noisy_pair")


def save_csv(path, records):
    with path.open('w', newline='', encoding='utf-8') as f:
        writer = csv.DictWriter(f, fieldnames=list(records[0]), lineterminator='\n')
        writer.writeheader()
        writer.writerows(records)


def dump(path, obj):
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=2, sort_keys=True)
                    + '\n', encoding='utf-8')


def bitstr(v):
    return ''.join(map(str, v))


def serialize(log):
    return [dict(time=t, rows=list(ids), attainable=[bitstr(col) for col in cols],
                 wanted=bitstr(goal)) for (cols, goal), (t, ids) in log.items()]


def describe(rows):
    counts = Counter(r["table"] or "none" for r in rows)
    fit = [r for r in rows if r["formula"]]
    return {"n": len(rows), "tables": dict(counts),
            "unresolved": sum(r["status"] == "unresolved" for r in rows),
            "fit": len(fit), "exact256": sum(r["exact256"] for r in fit),
            "test_correct": sum(r["correct128"] for r in fit),
            "test_total": 128*len(fit)}


def experiment(out):
    out.mkdir(parents=True, exist_ok=True)
    rows, events = [], []
    grouped = defaultdict(list)
    # Same seed mapping as v0.1/v0.2. Transfer and replication below are disjoint.
    for task in BASE_TASKS + ("replicate",):
        seeds = range(1000,2000) if task == "replicate" else range(200)
        for seed in seeds:
            variables, order = data.split(seed)
            truth = data.target(variables, "xor" if task == "replicate" else task)
            ids = order[:32]
            bits = [truth[x] for x in ids]
            flipped = ""
            if task == "noisy_pair":
                j = random.Random(87000+seed).randrange(32)
                bits[j] = 1-bits[j]
                flipped = ids[j]
            logs = engine.failures(ids, bits)
            for k, log in enumerate(logs, 1):
                if task != "xor" and k != 32:
                    continue
                # Only reachable signals and missing output patterns cross this boundary.
                status, table = engine.induce(tuple(log))
                formula = engine.search(table).fit(ids[:k], bits[:k])
                row = dict(seed=seed, prefix=k, task=task,
                           train_ids=' '.join(map(str, ids[:k])), labels=bitstr(bits[:k]),
                           table=table, status=status, flipped=flipped,
                           **data.evaluate(formula, truth, order[128:]))
                rows.append(row)
                grouped[task,k].append(row)
                if k == 32:
                    events.append({"seed":seed, "task":task, "signatures":serialize(log)})
    save_csv(out / 'trials.csv', rows)
    with (out/'events.jsonl').open('w', encoding='utf-8', newline='\n') as f:
        for event in events:
            f.write(json.dumps(event, separators=(',', ':'))+'\n')

    # An already induced gate is now frozen; no extra gate can be synthesized.
    frozen = grouped["xor",32][0]["table"]
    controls, ctrl = [], defaultdict(list)
    for task, seeds in (("xor",range(200)), ("transfer", range(3000,3200))):
        for seed in seeds:
            variables, order = data.split(seed)
            truth = data.target(variables, task)
            ids = order[:32]
            labels = [truth[x] for x in ids]
            for arm, table in (("closed", ""), ("frozen", frozen)):
                candidate = engine.search(table).fit(ids, labels)
                r = dict(task=task, seed=seed, arm=arm, table=table, status="fixed",
                         **data.evaluate(candidate, truth, order[128:]))
                controls.append(r)
                ctrl[task,arm].append(r)
    save_csv(out/'controls.csv', controls)
    # What would a blind uniform draw of a one-input gate achieve?
    # This is an exhaustive evaluation of the other tables, never used to induce a gate.
    inputs2 = ((0,0,1,1),(0,1,0,1))
    coverage = {s or 'base':len(engine.closure(inputs2, s))
                for s in ['']+[''.join(p) for p in product('01', repeat=2)]}
    first = []
    for seed in range(200):
        path = [grouped['xor',k][seed] for k in range(1,33)]
        def at(cond):
            return next((r['prefix'] for r in path if cond(r)), None)
        first.append(dict(seed=seed, first_failure=at(lambda r:r["status"]=="induced"),
                          first_table=next((r["table"] for r in path if r['table']), ''),
                          first_unary=at(lambda r:len(r['table'])==2),
                          first_exact=at(lambda r:r["exact256"]==1),
                          last_exact=path[-1]['exact256']))
    save_csv(out/'timeline.csv', first)
    summary = dict(at_32={task:describe(grouped[task,32]) for task in BASE_TASKS+("replicate",)},
                   xor_prefix={str(k):describe(grouped['xor',k]) for k in range(1,33)},
                   control={t+'_'+a:describe(rr) for (t,a),rr in ctrl.items()},
                   two_variable_functions=coverage,
                   first_tables=dict(Counter(r['first_table'] for r in first)),
                   median_first_unary=median(r['first_unary'] for r in first if r['first_unary']),
                   counts_by_gates={s or 'base':dict(Counter(v[-1] for v in engine.search(s).items))
                                    for s in ('',frozen)})
    dump(out/'summary.json', summary)
    print(json.dumps({k:v for k,v in summary.items() if k!='xor_prefix'}, ensure_ascii=False,indent=2))
    for k in (1,2,4,8,12,16,24,32):
        print(k,summary['xor_prefix'][str(k)])


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument('--out', default='results', type=Path)
    experiment(p.parse_args().out)
