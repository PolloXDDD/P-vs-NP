"""Finite regression check for inequality (2) in TRIMMED.md."""

from itertools import product


def check(groups, cap, slots):
    count = 0
    # Label zero represents an index outside every crossing set.
    options = [(0, 0)] + list(product(range(1, groups + 1), range(1, cap + 2)))
    for run in product(options, repeat=slots):
        totals = [0] * (groups + 1)
        for label, weight in run:
            totals[label] += weight
        if min(totals[1:]) < cap:
            continue
        for mask in range(1 << slots):
            kept = sum(min(cap, w) for i, (_, w) in enumerate(run)
                       if not (mask >> i) & 1)
            bound = cap * max(0, groups - mask.bit_count())
            if kept < bound:
                raise AssertionError((groups, cap, run, mask, kept, bound))
            count += 1
    return count


if __name__ == "__main__":
    cases = sum(check(g, d, t) for g, d, t in product(range(1, 4), range(1, 4), range(5)))
    print(f"Checked {cases:,} admissible cases.")
