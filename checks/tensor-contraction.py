"""Compare factor-table contraction with direct two-pass multilinear evaluation."""
from itertools import permutations, product
from random import Random

MODULUS = 1009
rng = Random(4242)


def random_matrix(width):
    return [[rng.randrange(MODULUS) for _ in range(width)] for _ in range(width)]


def row_times_vector(row, matrix):
    return [
        sum(row[i] * matrix[i][j] for i in range(len(row))) % MODULUS
        for j in range(len(matrix[0]))
    ]


def direct(n, sigma, width, first, second, middle, start, finish, point):
    answer = 0
    for bits in product((0, 1), repeat=n):
        weight = 1
        for i, bit in enumerate(bits):
            weight = weight * (point[i] if bit else 1 - point[i]) % MODULUS
        state = start[:]
        for i in range(n):
            state = row_times_vector(state, first[i][bits[i]])
        state = row_times_vector(state, middle)
        for j in range(n):
            i = sigma.index(j)
            state = row_times_vector(state, second[j][bits[i]])
        answer = (
            answer + weight * sum(a * b for a, b in zip(state, finish))
        ) % MODULUS
    return answer


def contract(n, sigma, width, first, second, middle, start, finish, point):
    domains = {f"b{i}": range(2) for i in range(n)}
    domains.update({f"s{i}": range(width) for i in range(1, n + 1)})
    domains.update({f"t{j}": range(width) for j in range(n)})
    factors = []

    for i in range(n):
        weight = point[i]
        if i == 0:
            scope = ("b0", "s1")
            table = {}
            for bit, target in product(range(2), range(width)):
                value = sum(
                    start[source] * first[0][bit][source][target]
                    for source in range(width)
                ) % MODULUS
                table[(bit, target)] = (
                    value * (weight if bit else 1 - weight)
                ) % MODULUS
        else:
            scope = (f"b{i}", f"s{i}", f"s{i + 1}")
            table = {}
            for bit, source, target in product(range(2), range(width), range(width)):
                table[(bit, source, target)] = (
                    first[i][bit][source][target]
                    * (weight if bit else 1 - weight)
                ) % MODULUS
        factors.append((scope, table))

    factors.append(
        (
            (f"s{n}", "t0"),
            {
                (left, right): middle[left][right] % MODULUS
                for left, right in product(range(width), range(width))
            },
        )
    )

    for j in range(n):
        i = sigma.index(j)
        if j == n - 1:
            scope = (f"b{i}", f"t{j}")
            table = {}
            for bit, source in product(range(2), range(width)):
                table[(bit, source)] = sum(
                    second[j][bit][source][target] * finish[target]
                    for target in range(width)
                ) % MODULUS
        else:
            scope = (f"b{i}", f"t{j}", f"t{j + 1}")
            table = {}
            for bit, source, target in product(range(2), range(width), range(width)):
                table[(bit, source, target)] = second[j][bit][source][target] % MODULUS
        factors.append((scope, table))

    def eliminate(factor_list, variable):
        involved = [factor for factor in factor_list if variable in factor[0]]
        remaining = [factor for factor in factor_list if variable not in factor[0]]
        scope = tuple(sorted(set().union(*(factor[0] for factor in involved))))
        others = tuple(name for name in scope if name != variable)
        table = {}
        for assignment in product(*(domains[name] for name in scope)):
            environment = dict(zip(scope, assignment))
            total = 0
            for value in domains[variable]:
                environment[variable] = value
                term = 1
                for factor_scope, factor_table in involved:
                    key = tuple(environment[name] for name in factor_scope)
                    term = term * factor_table[key] % MODULUS
                total = (total + term) % MODULUS
            table[tuple(environment[name] for name in others)] = total
        return remaining + [(others, table)]

    variables = set(domains)
    while variables:
        neighbors = {name: set() for name in variables}
        for scope, _ in factors:
            for left in scope:
                for right in scope:
                    if left != right and left in variables and right in variables:
                        neighbors[left].add(right)
        best_key = None
        best_variable = None
        for name in variables:
            adjacent = neighbors[name]
            fill = sum(
                1
                for left in adjacent
                for right in adjacent
                if left < right and right not in neighbors[left]
            )
            key = (fill, len(adjacent), name)
            if best_key is None or key < best_key:
                best_key = key
                best_variable = name
        factors = eliminate(factors, best_variable)
        variables.remove(best_variable)

    assert len(factors) == 1 and factors[0][0] == ()
    return factors[0][1][()]


checks = 0
for n, width in ((2, 3), (3, 3), (4, 3), (5, 2)):
    first = [[random_matrix(width) for _ in range(2)] for _ in range(n)]
    second = [[random_matrix(width) for _ in range(2)] for _ in range(n)]
    middle = random_matrix(width)
    start = [rng.randrange(MODULUS) for _ in range(width)]
    finish = [rng.randrange(MODULUS) for _ in range(width)]
    point = [rng.randrange(1, MODULUS - 1) for _ in range(n)]
    chosen = list(permutations(range(n)))
    if n == 5:
        chosen = chosen[:24]
    for sigma in chosen:
        assert direct(
            n, sigma, width, first, second, middle, start, finish, point
        ) == contract(
            n, sigma, width, first, second, middle, start, finish, point
        )
        checks += 1

print(f"{checks} dense two-pass tensor contractions match direct evaluation")
