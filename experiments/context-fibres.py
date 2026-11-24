"""Enumerate equal-length words sharing endpoints and outgoing-letter counts.

Run: python experiments/context-fibres.py
Only collisions of full path data after forgetting the local exit order count.
"""
from collections import defaultdict
from itertools import combinations, product


def exits(word, width):
    streams = defaultdict(str)
    for i in range(width, len(word)):
        streams[word[i-width:i]] += word[i]
    return streams


def experiment(n, width):
    groups = defaultdict(list)
    for bits in product("01", repeat=n):
        word = "".join(bits)
        streams = exits(word, width)
        counts = tuple(sorted((s, out.count("0"), out.count("1"))
                              for s, out in streams.items()))
        groups[word[:width], counts].append((word, streams))
    # For a pair count the occurrences of its least frequent differing context.
    best, example, pairs = 0, None, 0
    for fibre in groups.values():
        for (x, a), (y, b) in combinations(fibre, 2):
            choices = [len(a[s]) for s in a if a[s] != b[s]]
            assert choices
            score = min(choices)
            pairs += 1
            if score > best:
                best, example = score, (x, y)
    print(n, width, len(groups), pairs, best, example)


if __name__ == "__main__":
    print("length width fibres collision_pairs max_min_exit_count example")
    for width in (1, 2, 3, 4):
        experiment(12, width)
