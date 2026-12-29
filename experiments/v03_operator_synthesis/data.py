"""Environment and evaluator. The synthesis module does not import this file."""
import random


def split(seed):
    rng = random.Random(seed)
    variables = rng.sample(range(8), 3)
    ids = rng.sample(range(256), 256)
    return variables, ids


def target(variables, task):
    i, j, k = variables
    def value(x):
        a,b,c = [(x >> p) & 1 for p in (i, j, k)]
        return {"single": a, "pair": a & b, "nested": (a & b) | c,
                "xor": a ^ b, "noisy_pair": a & b,
                "transfer": (a & (1-b)) | c}[task]
    return tuple(value(x) for x in range(256))


def evaluate(candidate, truth, test):
    if candidate is None:
        return {"formula": "", "gates": "", "exact256": "", "correct128": ""}
    col, formula, gates = candidate
    success = [((col >> x) & 1) == t for x, t in enumerate(truth)]
    return {"formula": formula, "gates": gates, "exact256": int(all(success)),
            "correct128": sum(success[x] for x in test)}
