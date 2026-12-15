"""Check paired weights in R_m = (Z/mZ)[t]/(t^2 - t - 1)."""
from itertools import product
from random import Random


def ring_add(left, right, modulus):
    return ((left[0] + right[0]) % modulus, (left[1] + right[1]) % modulus)


def ring_mul(left, right, modulus):
    a, b = left
    c, d = right
    # (a + b t)(c + d t) = ac + (ad + bc + bd)t + bd t^2, t^2 = t + 1.
    return (
        (a * c + b * d) % modulus,
        (a * d + b * c + b * d) % modulus,
    )


def ring_scale(value, scalar, modulus):
    return ((value[0] * scalar) % modulus, (value[1] * scalar) % modulus)


rng = Random(261215)
unit_checks = 0
formula_checks = 0

for modulus in (2, 3, 4, 5, 7, 8, 9, 12, 15, 25, 36, 49):
    zero = (0, 0)
    one = (1 % modulus, 0)
    minus_one = (modulus - 1, 0)
    alpha = (0, 1 % modulus)
    beta = ring_add(one, ring_scale(alpha, -1, modulus), modulus)

    assert ring_mul(alpha, (modulus - 1, 1 % modulus), modulus) == one
    assert ring_mul(beta, (0, modulus - 1), modulus) == one
    assert ring_mul(alpha, beta, modulus) == minus_one
    assert ring_mul((1, 0), beta, modulus) == beta
    assert ring_mul((0, 1), alpha, modulus) == ring_mul(alpha, alpha, modulus)
    assert zero != one
    unit_checks += 1

    for n in range(1, 6):
        for _ in range(8):
            clauses = [
                [(rng.randrange(n), rng.randrange(2)) for _ in range(3)]
                for _ in range(rng.randrange(1, 5))
            ]
            occurrences = sum(clauses, [])
            count = sum(
                all(any(a[var] == sign for var, sign in clause) for clause in clauses)
                for a in product((0, 1), repeat=n)
            )
            paired_weight = one
            for _ in occurrences:
                paired_weight = ring_mul(paired_weight, minus_one, modulus)
            total = ring_mul(paired_weight, ring_scale(one, count, modulus), modulus)
            expected = ring_scale(
                one, -count if len(occurrences) % 2 else count, modulus
            )
            assert total == expected
            formula_checks += 1

print(
    f"{unit_checks} moduli and {formula_checks} paired-count identities verified"
)
