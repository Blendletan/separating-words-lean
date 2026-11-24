"""Exact orbit graph / run-compressed password checks. Python standard library."""
from collections import deque
from itertools import product
from math import prod


def orbit(mapping, q):
    visited = []
    while q not in visited:
        visited.append(q)
        q = mapping[q]
    return frozenset(visited[visited.index(q):])


def reach(graph, start):
    seen = {start}
    queue = deque([start])
    while queue:
        for target in graph[queue.popleft()]:
            if target not in seen:
                seen.add(target)
                queue.append(target)
    return seen


def sink_vertices(graph):
    descendants = {v: reach(graph, v) for v in graph}
    return {v for v in graph if all(v in descendants[w] for w in descendants[v])}


def binary_orbit_tests(k):
    maps = []
    for mapping in product(range(k), repeat=k):
        destinations = [orbit(mapping, q) for q in range(k)]
        if all(mapping[q] in destinations[q] for q in range(k)):
            maps.append((mapping, destinations))
    npaths = 0
    for (a, oa), (b, ob) in product(maps, repeat=2):
        orbits = [oa, ob]
        states = {q: {a[q], b[q]} for q in range(k)}
        graph = {}
        for letter in range(2):
            for cycle in set(orbits[letter]):
                graph[letter, cycle] = {(1-letter, orbits[1-letter][q]) for q in cycle}
        terminal = sink_vertices(graph)
        assert set().union(*(v[1] for v in terminal)) == sink_vertices(states)
        for start in graph:
            queue = deque([[start]])
            visited = {start}
            while queue:
                path = queue.popleft()
                if path[-1] in terminal:
                    break
                for v in graph[path[-1]] - visited:
                    visited.add(v)
                    queue.append(path + [v])
            assert path[-1] in terminal
            assert all(not (v[1] & w[1]) for i, v in enumerate(path) for w in path[i+2:])
            # Products bound reciprocal hit probabilities under exact orbit averaging.
            upper, numerator, denominator = 1, 1, 1
            for (j, u), (_, v) in zip(path, path[1:]):
                weight = sum(orbits[1-j][q] == v for q in u)
                assert weight >= max(1, len(u & v))
                numerator *= weight
                denominator *= len(u)
                upper *= max(1, len(u & v))
            assert numerator >= upper and denominator == prod(len(v[1]) for v in path[:-1])
            npaths += 1
    print(f"k={k}: {len(maps)**2} map pairs, {npaths} shortest paths")


def reader(password, alphabet):
    t = len(password)
    def step(j, a):
        if j == t or (j and password[j-1] == a):
            return j
        w = password[:j] + a
        return max(i for i in range(j+2) if w.endswith(password[:i]))
    return {a: [step(j, a) for j in range(t+1)] for a in alphabet}


def ternary_tests():
    letters = "abc"
    total = 0
    for t in range(1, 5):
        for digits in product(letters, repeat=t):
            password = "".join(digits)
            if any(a == b for a, b in zip(password, password[1:])):
                continue
            automaton = reader(password, letters)
            assert all(all(f[f[j]] == f[j] for j in range(t+1)) for f in automaton.values())
            assert sink_vertices({j: {m[j] for m in automaton.values()} for j in range(t+1)}) == {t}
            for length in range(8):
                for word in product(letters, repeat=length):
                    q = 0
                    for a in word:
                        q = automaton[a][q]
                    reduced = "".join(a for i, a in enumerate(word) if not i or a != word[i-1])
                    assert (q == t) == (password in reduced)
                    total += 1
    print(f"ternary idempotent readers: {total} password/word tests")


def check_power_paths(k, alphabet_size):
    maps = []
    for f in product(range(k), repeat=k):
        cycles = [orbit(f, q) for q in range(k)]
        if all(f[q] in cycles[q] for q in range(k)):
            maps.append((f, cycles))
    total = 0
    for letters in product(maps, repeat=alphabet_size):
        original = {q: {f[q] for f, _ in letters} for q in range(k)}
        sinks = sink_vertices(original)
        for q in range(k):
            # Explore all shortest successful paths, keeping the letters used.
            paths = [(q, [])]
            while not any(v in sinks for v, _ in paths):
                paths = [(dest, path + [(j, cycles[v])]) for v, path in paths
                         for j, (_, cycles) in enumerate(letters) for dest in cycles[v]]
            for v, path in paths:
                if v not in sinks:
                    continue
                assert len(path) < k and len(set(path)) == len(path)
                assert all(i != j for (i, _), (j, _) in zip(path, path[1:]))
                total += 1
    print(f"k={k}, alphabet={alphabet_size}: {len(maps)**alphabet_size} tuples, {total} shortest power paths")


if __name__ == "__main__":
    for degree in (2, 3, 4):
        binary_orbit_tests(degree)
    ternary_tests()
    check_power_paths(3, 3)
