"""Exhaustively compare random small adaptive DAGs and their expanded DAGs."""
from functools import lru_cache
from itertools import product
from random import Random

rng = Random(714)
total = 0
for n in range(1, 7):
    for _ in range(35):
        s = rng.randrange(1, 14)
        nodes = [(rng.randrange(n), rng.randrange(v+1,s+2), rng.randrange(v+1,s+2))
                 for v in range(s)]
        past = [set() for _ in range(s+2)]
        future = [set() for _ in range(s+2)]
        for v, (x,l,r) in enumerate(nodes):
            for w in (l,r):
                past[w].update(past[v] | {x})
        for v in reversed(range(s)):
            x,l,r = nodes[v]
            future[v] = {x} | future[l] | future[r]
        live = [p & f for p,f in zip(past,future)]
        @lru_cache(None)
        def expand(v, saved):
            if v >= s:
                return (v-s,)
            cache = dict(saved)
            x,l,r = nodes[v]
            def follow(b,w):
                return (w, tuple(sorted((cache | {x:b}).items() & {
                    (y,z) for y in live[w] for z in (0,1)
                })))
            if x in cache:
                return (None, follow(cache[x], (l,r)[cache[x]]))
            return (x,follow(0,l),follow(1,r))
        def check_paths(state, seen):
            node = expand(*state)
            if len(node)==1:
                return
            x,*edges = node
            if x is not None:
                assert x not in seen
                seen = seen | {x}
            for dst in edges:
                check_paths(dst, seen)
        check_paths((0,()),set())
        for a in product((0,1), repeat=n):
            v = 0
            while v < s:
                x,l,r = nodes[v]
                v = (l,r)[a[x]]
            state = (0,())
            while len(node := expand(*state)) > 1:
                state = node[1] if node[0] is None else node[1+a[node[0]]]
            assert node[0] == v-s
            total += 1
        assert expand.cache_info().currsize <= sum(3**len(b) for b in live)
print(f'{total} assignments verified; all expanded paths read once')
