def decide(initial, history, L, H, n):
    seen = tuple(initial) + tuple((x, b) for _, x, b in history)
    ones = {x for x, b in seen if b}
    zeros = {x for x, b in seen if not b}
    if L[0] == H[0]:
        return 'L'
    # Marginalize over all four-variable truth tables with a uniform prior.
    models = []
    for mask in range(1 << 8):
        if mask.bit_count() != 4:
            continue
        pos = {x & mask for x in ones}
        neg = {x & mask for x in zeros}
        if pos.isdisjoint(neg):
            models.append((mask, pos, neg, 2.0 ** (-len(pos) - len(neg))))

    scores = []
    for x, votes, yes, index in (L, H):
        lower = any(x & z == x for z in zeros)
        upper = any(x & o == o for o in ones)
        p3 = yes if lower else n - yes if upper else 0
        p4 = 0.0
        if lower or upper:
            for mask, pos, neg, weight in models:
                bias = ((x & mask) in pos) - ((x & mask) in neg)
                p4 += weight * (1 + (bias if lower else -bias)) / 2
        # Equal prior mass for 12506 distinct small functions and 70 masks.
        scores.append((p3 / 12506 + p4 / 70, min(yes, n - yes), votes, -index))
    return 'L' if scores[0] >= scores[1] else 'H'
