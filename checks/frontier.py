"""Check fixed-schedule cache compilation on random small layered programs."""
from itertools import product
from random import Random

def frontiers(schedule):
    return [set(schedule[:t]) & set(schedule[t:]) for t in range(len(schedule)+1)]

def compile_bp(schedule, layers, width):
    bags = [sorted(b) for b in frontiers(schedule)]
    trans = []
    for t, x in enumerate(schedule):
        table = {}
        for u in range(width):
            for bits in product((0,1), repeat=len(bags[t])):
                a = dict(zip(bags[t], bits))
                choices = (a[x],) if x in a else (0,1)
                table[u,bits] = tuple(
                    (layers[t][u][b], tuple(a[y] if y != x else b for y in bags[t+1]))
                    for b in choices
                )
        trans.append(table)
    return trans

def run(schedule, trans, output, assignment):
    state = (0, ())
    for x, table in zip(schedule, trans):
        choices = table[state]
        state = choices[0] if len(choices) == 1 else choices[assignment[x]]
    return output[state[0]]

rng = Random(461)
checks = 0
for n in range(1,7):
    for _ in range(30):
        width = rng.randrange(1,5)
        schedule = [rng.randrange(n) for _ in range(rng.randrange(0,2*n+1))]
        layers = [[(rng.randrange(width), rng.randrange(width)) for _ in range(width)] for _ in schedule]
        output = [rng.randrange(2) for _ in range(width)]
        bp = compile_bp(schedule, layers, width)
        k = max(map(len, frontiers(schedule)))
        assert all(len(tab) <= width * 2**k for tab in bp)
        for a in product((0,1), repeat=n):
            u = 0
            for x, layer in zip(schedule, layers):
                u = layer[u][a[x]]
            assert run(schedule, bp, output, a) == output[u]
            checks += 1
print(f'{checks} assignments verified')
