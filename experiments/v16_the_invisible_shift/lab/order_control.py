"""Post hoc check of record order for the fixed hypothesis family, using the existing data."""
import json
import random
import sys
from pathlib import Path
root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / 'opaque'))
from learn import fit, predict

def check():
    audit = {}
    for number, name in enumerate(['train', 'test', 'stress']):
        path = root / ('opaque' if name == 'train' else 'data') / (name + '.json')
        original = json.loads(path.read_text())
        seed = 312160 + number
        rng = random.Random(seed)
        perm = list(range(len(original)))
        rng.shuffle(perm)
        moved = []
        for i in perm:
            rows = list(original[i]['x'])
            rng.shuffle(rows)
            moved.append({'x':rows, 'y':original[i]['y']})
        def parity(records):
            return sum(1-i%2 == r['y'] for i,r in enumerate(records))
        assert parity(original) == len(original)
        if name == 'train':
            scores = fit(moved)
            assert scores == fit(original)
            assert [k for k,v in scores.items() if v == len(moved)] == [((2,4),2)]
        hits = sum(predict(r['x']) == r['y'] for r in moved)
        assert hits == len(original)
        audit[name] = dict(seed=seed, records=len(original), original_parity=parity(original),
                           shuffled_parity=parity(moved), shuffled_rule=hits)
    return audit

if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
