"""Independent checks on seed 0, fold 0. Run python validation.py [--root raw] [--near].
No input is modified. The older controls run afresh in a temporary directory.
"""
import argparse
import tempfile
from pathlib import Path
import experiment as e
import numpy as np
import run, questions  # experiment puts this bundle's prev/ first on sys.path

eq = np.testing.assert_array_equal


def prior_votes(pair, histories, first, values):
    """Rebuild forecasts from earlier batches only, without Forecaster or choose."""
    estimates, keys = [], []
    for observer, history in zip(pair, histories):
        key = first + 32 * (values > 0)
        h = .35 * np.tanh(observer.w[key])
        if observer.history:
            h = np.column_stack((h, np.eye(32)[first] * values[:, None]))
        scores = np.abs(np.tanh(h @ observer.v))
        scores[np.arange(len(first)), first] = 0
        bins = np.clip((scores.sum(1)*10/31).astype(int), 0, 9)
        levels = [np.zeros_like(first), first//16, key, 10*key + bins]
        p = np.full((len(first), 2), .5)
        for table, codes in zip(history, levels):
            stats = table[codes]
            p = (8*p + stats[:, 1:]) / (8 + stats[:, :1])
        keys.append(levels)
        estimates.append(p)
    est = np.stack(estimates, axis=1)
    votes = est.argmin(2)+1
    votes[est[:, :, 0] == est[:, :, 1]] = 0
    winners = np.where(votes[:, 0] == votes[:, 1], votes[:, 0], 0)
    return est, votes, winners, keys


def replay(d, mode, train, orders, batches, firsts):
    pair = [e.Observer(12, False, [71, 0, 0]), e.Observer(64, True, [83, 0, 0])]
    for i in range(e.WARM):
        run.step(pair, orders[i], train[batches[i]], '-', .4)
    records = [[np.zeros((n, 3)) for n in (1, 2, 64, 640)] for _ in pair]
    eq(d['first'], firsts)
    eq(np.sort(d['auto'], axis=1), np.sort(d['shuffle'], axis=1))
    for i, first in enumerate(firsts):
        j = e.WARM+i
        y = train[batches[j]]
        est, votes, roles, keys = prior_votes(pair, records, first, y[np.arange(len(y)), first])
        eq(est.astype('f4'), d['est'][i])
        eq(votes, d['vote'][i])
        eq(roles, d['auto'][i])
        err = (e.prediction(pair, orders[j], y, roles) if mode == 'predict'
               else e.observation(pair, first, y, roles))
        eq(err*16, d['auto_wrong'][i])
        for history, levels in zip(records, keys):
            for table, codes in zip(history, levels):
                np.add.at(table, codes, np.column_stack((np.ones(len(y)), err)))
    for label, net in zip('HA', pair):
        for param in 'wv':
            np.testing.assert_allclose(getattr(net, param), d[label+param], rtol=1e-10, atol=1e-11)
    return pair


def separation(d, pair, test, q, start):
    """Flip every hidden answer and erase the partner, separately for each path."""
    idx = e.ARMS.index('auto')
    for k, paths in enumerate(d['paths'][idx]):
        for j, path in enumerate(paths):
            assert (np.diff(np.sort(path.astype(int), axis=1), axis=1) > 0).all()
            changed = 1-test
            np.put_along_axis(changed, path, np.take_along_axis(test, path, axis=1), axis=1)
            models = e.copy.deepcopy(pair)
            models[1-j].w.fill(0)
            models[1-j].v.fill(0)
            predicted, traversed = e.exam(models, changed, q, start)
            eq(traversed[k, j], path)
            eq(np.packbits(predicted[k, j], axis=-1), d['pred'][idx, k, j])
            eq(models[j].w, pair[j].w)
            eq(models[j].v, pair[j].v)
            assert models[j].t == pair[j].t


def controls(d, mode, strict, q):
    """Retrain the six shared arms with the old training loops and compare bits."""
    assert e.ARMS[:6] == run.ARMS[:6] == ['pre','solo','fixedH','fixedA','altH','altA']
    pred = np.unpackbits(d['pred'][:6], axis=-1)
    with tempfile.TemporaryDirectory() as tmp:
        if mode == 'predict':
            name = run.trial((tmp, 'main', 0, 0), grouped=strict)
        else:
            name = questions.follow((tmp, 0, 0, strict))
        with np.load(Path(tmp)/(name+'.npz')) as old:
            eq(old['ids'], d['ids'])
            if mode == 'probe':
                eq(q, old['q'])
                eq(old['paths'][:6], d['paths'][:6, 1])
                eq(old['active'][:6], d['pred'][:6, 1])
                common = old['fixed'][:6]
            else:
                eq(q, old['q'][0])
                common = old['pred'][:6, 0]
            eq(np.packbits(pred[:, 0][..., e.hidden_cols(q)], axis=-1), common)


def validate(root, split):
    near, far, folds = e.data()
    e.check(near, far)
    if split == 'strict':
        folds = e.by_function(near)
        assert set(map(tuple, near[folds == 0, :16])).isdisjoint(map(tuple, near[folds != 0, :16]))
    train = near[folds != 0]
    test = np.vstack((near[folds == 0], far))
    orders, batches, _ = e.schedule(0, 0, train)
    rng = np.random.default_rng([377, 0, 0])
    for mode in ('predict', 'probe'):
        firsts = (rng.integers(32, size=(e.LESSONS, e.BATCH)) if mode == 'probe'
                  else np.repeat(orders[e.WARM:-1, 0, None], e.BATCH, axis=1))
        start = rng.integers(32, size=len(test)) if mode == 'probe' else None
        with np.load(root/f'{split}_{mode}_00_0.npz') as f:
            d = dict(f)
        eq(d['ids'], np.flatnonzero(folds == 0))
        pair = replay(d, mode, train*2.-1, orders, batches, firsts)
        separation(d, pair, test, orders[-1], start)
        controls(d, mode, split == 'strict', orders[-1])
        print(split, mode, 'seed 0 fold 0: roles, isolation, six previous controls passed.', flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root', type=Path, default=e.HERE/'raw')
    p.add_argument('--near', action='store_true', help='also check the original split')
    args = p.parse_args()
    validate(args.root, 'strict')
    if args.near:
        validate(args.root, 'near')
