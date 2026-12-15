"""Check the multilinear projection identity from literal copies to formula variables."""
from fractions import Fraction
from itertools import product
from random import Random

rng = Random(2718)
cases = 0
points = 0
sample_points = [
    [Fraction(1, 3) for _ in range(4)],
    [Fraction(2, 5), Fraction(4, 5), Fraction(1, 7), Fraction(3, 7)],
    [Fraction(-1, 2), Fraction(3, 2), Fraction(0, 1), Fraction(1, 1)],
]

for n in range(1, 5):
    for case in range(24):
        clauses = [
            [(rng.randrange(n), rng.randrange(2)) for _ in range(3)]
            for _ in range(rng.randrange(1, 5))
        ]
        used = sorted({var for clause in clauses for var, _ in clause})
        remap = {var: j for j, var in enumerate(used)}
        clauses = [
            [(remap[var], sign) for var, sign in clause]
            for clause in clauses
        ]
        literals = sum(clauses, [])
        m = len(used)
        groups = [[] for _ in range(m)]
        for i, (var, _) in enumerate(literals):
            groups[var].append(i)
        reps = {groups[j][0]: j for j in range(m)}
        N = len(literals)

        accepted = []
        for z in product((0, 1), repeat=N):
            consistent = all(len({z[i] for i in group}) == 1 for group in groups)
            # Evaluate the two stages separately to mirror the two-pass program.
            if not consistent:
                continue
            clause_ok = True
            offset = 0
            for clause in clauses:
                clause_ok &= any(
                    z[offset + t] == clause[t][1] for t in range(3)
                )
                offset += 3
            if clause_ok:
                accepted.append(z)

        original_solutions = [
            a for a in product((0, 1), repeat=m)
            if all(any(a[var] == sign for var, sign in clause) for clause in clauses)
        ]
        assert len(accepted) == len(original_solutions)

        for xs in sample_points:
            x = list(xs[:m])
            copy_weights = []
            for i in range(N):
                copy_weights.append(x[reps[i]] if i in reps else Fraction(1, 2))

            def interpolation_value(bits, weights):
                total = Fraction(0)
                for assignment in bits:
                    term = Fraction(1)
                    for bit, w in zip(assignment, weights):
                        term *= w if bit else 1 - w
                    total += term
                return total

            lhs = interpolation_value(accepted, copy_weights)
            rhs = Fraction(1, 2 ** (N - m)) * interpolation_value(
                original_solutions, x
            )
            assert lhs == rhs, (n, clauses, x, lhs, rhs)
            points += 1
        cases += 1

print(f"{cases} formulas and {points} rational projection points verified")
