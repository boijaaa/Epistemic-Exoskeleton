def decide(initial, history, L, H, n):
    last = history[-1][0] if history else None
    streak = 0
    for direction, _, _ in reversed(history):
        if direction != last:
            break
        streak += 1
    if streak >= 3:
        return 'H' if last == 'L' else 'L'

    best = None
    for direction, (x, votes, yes, index) in (('L', L), ('H', H)):
        if not n:
            seen = initial + tuple((q, bit) for _, q, bit in history)
            votes = sum((not bit and x & q == x) if direction == 'L'
                        else (bit and x & q == q) for q, bit in seen)
        split = min(yes, n - yes)
        rank = (votes, split, direction != last, -index)
        if best is None or rank > best:
            best, choice = rank, direction
    return choice
