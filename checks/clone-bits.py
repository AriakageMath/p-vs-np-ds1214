"""Small exact check of the two-pass literal-copy counting reduction."""
from fractions import Fraction
from itertools import product
from random import Random

rng = Random(314)
cases = 0
for n in range(1, 5):
    for _ in range(20):
        clauses = [[(rng.randrange(n), rng.randrange(2)) for _ in range(3)]
                   for _ in range(rng.randrange(1, 4))]
        literals = sum(clauses, [])
        count = sum(all(any(a[v] == sign for v, sign in row) for row in clauses)
                    for a in product((0, 1), repeat=n))
        groups = [[i for i, (v, _) in enumerate(literals) if v == j] for j in range(n)]
        groups = [g for g in groups if g]
        copied = 0
        for z in product((0, 1), repeat=len(literals)):
            consistent = all(all(z[i] == z[g[0]] for i in g) for g in groups)
            clauses_true = all(any(z[i] == literals[i][1] for i in range(k, k + 3))
                               for k in range(0, len(z), 3))
            copied += consistent and clauses_true
        assert Fraction(copied, 2 ** len(literals)) * 2 ** len(literals) * 2 ** (n-len(groups)) == count
        cases += 1
print(f'{cases} exhaustive small counting comparisons passed')
