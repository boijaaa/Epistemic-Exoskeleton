"""Export §7 representatives in the order checked by SeedCheck.lean."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from lift import SEEDS, cut, family, groups, initial


def certificates():
    for m in range(9, 41):
        start = 2 * cut(m) + 1
        for b in range(m + 1, start + 2 * m):
            if f"{b},{m}" not in SEEDS:
                raise ValueError((b, m))
            digits, marked = initial(b, m)
            anchors = []
            masks = []
            for r, blocks in enumerate(family(b, m)):
                anchor = next(g for g in blocks if 0 in g)
                chosen, = (j for j in anchor if (r, j) in marked)
                anchors.append(chosen)
                masks.append(sum(1 << j for j in range(b) if (r, j) in marked))
            yield [m, b, groups(b, m), *digits, *anchors, *masks]


if __name__ == "__main__":
    sys.stdout.reconfigure(newline="\n")
    for record in certificates():
        print(*record)
