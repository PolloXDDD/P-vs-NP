"""Independent grid model counts via row-wise independent-set DP.

A false vertex in a positive edge CNF is a selected independent-set
vertex. This checker does not use cylinder sums or modular contraction.
"""

def independent_sets(side: int) -> int:
    rows = [mask for mask in range(1 << side) if not (mask & (mask << 1))]
    counts = {row: 1 for row in rows}
    for _ in range(side - 1):
        counts = {
            row: sum(count for prev, count in counts.items() if not (row & prev))
            for row in rows
        }
    return sum(counts.values())


if __name__ == "__main__":
    for side in range(2, 11):
        print(side, independent_sets(side))
