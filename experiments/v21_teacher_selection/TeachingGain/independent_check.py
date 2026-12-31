"""Replay gain and trial for seed 0, fold 0, using three complete pairs.
Usage: python independent_check.py [raw/s00_f0.npz]. No files are written.
"""
import sys
from copy import deepcopy
from pathlib import Path
import gain as g
import numpy as np
from base.experiment import observation

eq = np.testing.assert_array_equal


def same_state(a, b):
    eq(a.t, b.t)
    for x, y in zip([a.w, a.v, *a.m, *a.s], [b.w, b.v, *b.m, *b.s]):
        eq(x, y)
        assert not np.shares_memory(x, y)


def score(net, rows, start, j):
    qs, _, _, logits = g.ask(net, rows, start, j == 0)
    wrong = (logits >= 0) != (rows > 0)
    np.put_along_axis(wrong, qs.T, False, axis=1)
    return wrong.sum(1)


def direct_effect(errors):
    # Sorted by teacher: H's effect is measured on A, A's effect on H.
    h, a = (errors == 0).sum(-1)
    return np.array([a[1]-a[0], h[1]-h[0]])


def pick(x):
    if x[0] > 0 and x[0]-x[1] >= 1e-12:
        return 1
    if x[1] > 0 and x[1]-x[0] >= 1e-12:
        return 2
    return 0


def replay(saved, arm, plan, initial):
    near, far, ids, orders, batches, first, aux, test_first = plan
    train, select, audit = [near[ix] * 2.-1 for ix in ids[:3]]
    pair = deepcopy(initial)
    estimate = np.zeros(2)
    for t in range(g.LESSONS):
        k = g.WARM+t
        y, start = train[batches[k]], first[t]
        if arm == 'gain':
            eq(saved['estimate'][t], estimate)
            decision = pick(estimate)  # sealed before the current batch
        # Pre-update accuracy for the common observations, on audit only.
        q = orders[k]
        keep = np.setdiff1d(np.arange(32), q)
        for j, net in enumerate(pair):
            p = net.predict(q, audit[:, q])
            miss = ((p[:, keep] >= 0) != (audit[:, keep] > 0)).sum(1)
            eq(saved[arm+'_own'][t, j], [(miss == 0).sum(), miss.sum()])
        # Three full updates from identical optimizer and weight states.
        copies = [deepcopy(pair) for _ in range(3)]
        for r, networks in enumerate(copies):
            observation(networks, start, y, np.full(g.BATCH, r))
        same_state(copies[0][0], copies[1][0])
        same_state(copies[0][1], copies[2][1])
        # Compare optimized branches to the full-pair results, including Adam.
        if t in (0, g.LESSONS//2, g.LESSONS-1):
            tours = [g.ask(m, y, start, j == 0)[:2] for j, m in enumerate(pair)]
            baseline = deepcopy(pair)
            fast = g.branches(pair, tours, y)
            for j in range(2):
                same_state(baseline[j], pair[j])
                same_state(fast[j][0], copies[0][j])
                same_state(fast[j][1], copies[2-j][j])
        # No selector has access to the audit scores.
        for label, rows, starts in [('val', select, aux[t, :33]), ('audit', audit, aux[t, 33:])]:
            errors = np.array([[score(copies[r][j], rows, starts, j) for r in (0, 2-j)]
                               for j in range(2)])
            eq(errors, saved[arm+'_'+label][t])
            eq(direct_effect(errors), g.impact(errors))
            if label == 'val':
                delta = direct_effect(errors)
                if arm == 'trial':
                    decision = pick(delta)
        eq(saved[arm][t], np.full(g.BATCH, decision))
        pair = copies[decision]
        estimate = .9*estimate + .1*delta
    for j, net in enumerate(pair):
        for attr in ('w', 'v'):
            np.testing.assert_allclose(getattr(net, attr), saved[f'{arm}_{j}_{attr}'],
                                       rtol=1e-10, atol=1e-11)
    # Flip every unobserved bit and blank the partner, independently for each
    # observer, starting query and exam type. The paths and guesses must match.
    i = g.ARMS.index(arm)
    target = np.vstack((near[ids[-1]], far))
    for rep, start in enumerate(test_first):
        for mode in range(2):
            for j in range(2):
                ix = i, rep, mode, j
                observed = saved['paths'][ix]
                assert np.all(np.diff(np.sort(observed.astype(int), axis=1), axis=1) > 0)
                changed = 1-target
                np.put_along_axis(changed, observed, np.take_along_axis(target, observed, axis=1), axis=1)
                frozen = deepcopy(pair)
                frozen[1-j].w.fill(0)
                frozen[1-j].v.fill(0)
                pred, paths = g.exam(frozen, changed, orders[-1], start)
                eq(paths[mode, j], observed)
                eq(np.packbits(pred[mode, j], axis=-1), saved['pred'][ix])
                same_state(pair[j], frozen[j])
    print(arm, 'passed: three-pair replay, role timing, assessment and exam isolation', flush=True)


def main(path):
    with np.load(path, allow_pickle=False) as f:
        saved = dict(f)
    plan = g.plan(0, 0)
    near, far, ids, orders, batches, _, _, starts = plan
    eq(np.sort(np.concatenate(ids)), np.arange(len(near)))
    eq([len(x) for x in ids], [132, 33, 33, 66])
    for group, key in zip(ids, ('train_ids','val_ids','audit_ids','ids')):
        eq(group, saved[key])
    for i, a in enumerate(ids):
        for b in ids[:i]:
            assert set(map(tuple, near[a, :16])).isdisjoint(map(tuple, near[b, :16]))
    assert set(map(tuple, near)).isdisjoint(map(tuple, far))
    eq(starts, saved['first'])
    eq(orders[-1], saved['q'])
    assert batches.min() >= 0 and batches.max() < len(ids[0])
    for x in ([1, 1], [0, 0], [0, -1], [-2, -1], [1, 0], [-1, 1], [2, 1]):
        eq(pick(x), g.winner(x))
    initial = [g.Observer(12, False, [71,0,0]), g.Observer(64, True, [83,0,0])]
    train = near[ids[0]] * 2.-1
    for t in range(g.WARM):
        g.step(initial, orders[t], train[batches[t]], '-', .4)
    for arm in ('gain', 'trial'):
        replay(saved, arm, plan, initial)


if __name__ == '__main__':
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent/'raw'/'s00_f0.npz')
