"""Exact short-word search for simultaneous permutations on the image of W."""
from itertools import product
from math import lcm


def fails(word, pair):
    x, y = pair
    w = list(range(len(x)))
    for letter in word:
        f = pair[letter]
        w = [f[q] for q in w]
    image = set(w)
    return any(len({w[f[q]] for q in image}) < len(image) for f in (x, y))


def lift_check(k, word, pairs):
    exponent = 1
    for i in range(2, k+1):
        exponent = lcm(i, exponent)
    left = word + ((0,) + word) * exponent + ((1,) + word) * exponent
    right = word + ((1,) + word) * exponent + ((0,) + word) * exponent
    assert left != right and left.count(0) == right.count(0)
    for pair in pairs:
        for start in range(k):
            a = b = start
            for x, y in zip(left, right):
                a, b = pair[x][a], pair[y][b]
            assert a == b
    print("lift verified", "length", len(left), "pair/start cases", k*len(pairs))


def search(k, limit, permutation_first=False):
    maps = list(product(range(k), repeat=k))
    pairs = [(a, b) for a in maps if not permutation_first or len(set(a)) == k
             for b in maps]
    obstructions = []
    for length in range(limit+1):
        for w in product(range(2), repeat=length):
            if any(fails(w, pair) for pair in obstructions):
                continue
            witness = next((p for p in pairs if fails(w, p)), None)
            if witness is None:
                print(k, permutation_first, "shortest", length, "".join(map(str, w)),
                      "tested against", len(pairs), "labeled pairs")
                lift_check(k, w, pairs)
                return
            obstructions.append(witness)
    print(k, permutation_first, "no word through", limit, "obstruction pairs", len(obstructions))


if __name__ == "__main__":
    search(2, 5)
    search(3, 14)
    search(3, 14, True)
    search(4, 12)
