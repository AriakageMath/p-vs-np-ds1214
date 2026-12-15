"""Enumerate subsets of even parity; test closure under ternary majority."""
from itertools import combinations

for n in range(2, 6):
    points = [x for x in range(1 << n) if x.bit_count() % 2 == 0]
    best = 0
    for mask in range(1 << len(points)):
        k = mask.bit_count()
        if k <= best:
            continue
        subset = {x for i, x in enumerate(points) if (mask >> i) & 1}
        if all(((x & y) | (x & z) | (y & z)) in subset
               for x, y, z in combinations(subset, 3)):
            best = k
    expected = 1 << (n // 2)
    assert best == expected, (n, best, expected)
    print(f'n={n} subsets={1 << len(points)} max={best}')
