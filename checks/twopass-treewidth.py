"""Exact treewidth of the two-pass factor interaction graph for small n."""
from functools import lru_cache
from itertools import permutations


def factor_graph(n, perm):
    # Vertices 0..n-1 are A_i, n..2n-1 are B_j, and 2n is the midpoint C.
    size = 2 * n + 1
    adjacency = [set() for _ in range(size)]

    def add_edge(left, right):
        adjacency[left].add(right)
        adjacency[right].add(left)

    for i in range(n - 1):
        add_edge(i, i + 1)
        add_edge(n + i, n + i + 1)
    for i in range(n):
        add_edge(i, n + perm[i])
    add_edge(2 * n, n - 1)
    add_edge(2 * n, n)
    return adjacency


def exact_treewidth(adjacency):
    size = len(adjacency)

    @lru_cache(None)
    def solve(remaining, tables):
        if not remaining:
            return 0
        remaining_set = set(remaining)
        graph = [set(row) for row in tables]
        best = size
        for vertex in remaining:
            neighbors = graph[vertex] & remaining_set
            width = len(neighbors)
            if width >= best:
                continue
            filled = [set(row) for row in graph]
            neighbors = list(neighbors)
            for i, left in enumerate(neighbors):
                for right in neighbors[i + 1:]:
                    filled[left].add(right)
                    filled[right].add(left)
            next_remaining = tuple(v for v in remaining if v != vertex)
            for other in range(size):
                filled[other].discard(vertex)
            candidate = max(
                width,
                solve(next_remaining, tuple(tuple(sorted(row)) for row in filled)),
            )
            best = min(best, candidate)
        return best

    initial = tuple(tuple(sorted(row)) for row in adjacency)
    return solve(tuple(range(size)), initial)


def has_treewidth_at_most_two(n, perm):
    adjacency = factor_graph(n, perm)
    size = len(adjacency)
    masks = [sum(1 << neighbor for neighbor in row) for row in adjacency]

    @lru_cache(None)
    def eliminate(graph, remaining):
        if not remaining:
            return True
        candidates = []
        rest = remaining
        while rest:
            bit = rest & -rest
            vertex = bit.bit_length() - 1
            rest -= bit
            neighbors = graph[vertex] & remaining
            if neighbors.bit_count() <= 2:
                candidates.append((vertex, neighbors))
        for vertex, neighbors in candidates:
            next_remaining = remaining & ~(1 << vertex)
            next_graph = [0] * size
            neighbor_list = [
                index for index in range(size) if (neighbors >> index) & 1
            ]
            for index in range(size):
                if index == vertex:
                    continue
                next_graph[index] = graph[index] & next_remaining
            for left in neighbor_list:
                for right in neighbor_list:
                    if left != right:
                        next_graph[left] |= 1 << right
            if eliminate(tuple(next_graph), next_remaining):
                return True
        return False

    return eliminate(tuple(masks), (1 << size) - 1)


checks = 0
for n in range(1, 6):
    identity = tuple(range(n))
    reverse = tuple(reversed(range(n)))
    assert exact_treewidth(factor_graph(n, identity)) == (2 if n < 3 else 3)
    assert exact_treewidth(factor_graph(n, reverse)) == 2
    checks += 2

distribution = {}
for perm in permutations(range(5)):
    width = exact_treewidth(factor_graph(5, perm))
    distribution[width] = distribution.get(width, 0) + 1
    checks += 1
assert distribution == {2: 2, 3: 98, 4: 20}
print(f"{checks} exact factor-graph treewidths verified; n=5 distribution={distribution}")

for n in range(3, 9):
    all_perms = list(permutations(range(n)))
    width_two = [
        perm for perm in all_perms if has_treewidth_at_most_two(n, perm)
    ]
    expected = [
        tuple(reversed(range(n))),
        tuple([n - 2, n - 1] + list(reversed(range(n - 2)))),
    ]
    assert set(width_two) == set(expected), (n, width_two)
    checks += len(all_perms)
print(
    f"{checks} total checks passed; for 3<=n<=8 exactly two permutations have treewidth 2"
)
