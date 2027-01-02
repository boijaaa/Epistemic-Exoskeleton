"""Create the 184-digit ambiguous input. No claim of sufficiency."""
from balance import example
from visible import certify
from pathlib import Path

def render(x):
    return ''.join("0123456789AB"[d] for d in reversed(x))

lines=Path(__file__).with_name('groups.txt').read_text().splitlines()
P=[[[int(x,12) for x in group] for group in row.split()] for row in lines]
w,y=example(12,P)
assert len(w)==184 and certify(12,10,w,y)>=2  # early exit once nonuniqueness is seen
print("Not sufficient. At least two normalized namings.")
print(render(w))
print(render(y))
