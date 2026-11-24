"""Exact checks of the sparse polynomial certificate and the modular DFA."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import ceil, isqrt, log, prod, sqrt
from random import Random


def kernel(s, t, n):
    if t == 0:
        return Fraction(1)
    u = 1 - Fraction(2*t, n)
    prev, cur = Fraction(1), u
    for _ in range(1, s):
        prev, cur = cur, 2*u*cur - prev
    return (1-cur) / (s*s*(1-u))


def certificate(A, B, n, spacing):
    difference = A ^ B
    first = min(difference)
    signed = {a-first: (1 if a in A else -1) for a in difference}
    normalization = signed[0]
    J = ceil(log(n+1))
    T = J*spacing
    early = [a for a in signed if 0 < a < T]
    assert len(early) <= 2*J
    s = ceil(2*sqrt(n/T)) if T <= n else 1
    if T <= n:
        # The proof gives n² e^(2J); use an integer upper bound here.
        assert prod(Fraction(T, a) for a in early) <= n*n*9**J
    Q = 6*J
    total, tail = Fraction(), Fraction()
    for t, sign in signed.items():
        h = prod(1-Fraction(t, a) for a in early)
        value = h * kernel(s, t, n)**Q
        total += normalization*sign*value
        if t >= T:
            tail += abs(value)
    assert total > 0 and tail < 1
    return len(early) + Q*(s-1)


def spaced_set(rng, n, spacing):
    points = list(range(n+1))
    rng.shuffle(points)
    chosen = set()
    for a in points:
        if all(abs(a-b) >= spacing for b in chosen):
            chosen.add(a)
    return chosen


def check_certificates():
    rng = Random(773)
    count = adjacent = nonempty_tail = 0
    for n in (8, 32, 97, 256):
        for spacing in (1, 2, 5, 11, n):
            if spacing > n:
                continue
            # A and B one position apart stress the small first denominator.
            A = set(range(0, n+1, max(2, spacing)))
            samples = [(A, {a+1 for a in A if a<n})]
            samples += [(spaced_set(rng, n, spacing), spaced_set(rng, n, spacing))
                        for _ in range(8)]
            for A, B in samples:
                if A == B:
                    continue
                ordered = sorted(A ^ B)
                adjacent += len(ordered) >= 2 and ordered[1] == ordered[0]+1
                nonempty_tail += ordered[-1]-ordered[0] >= spacing*ceil(log(n+1))
                degree = certificate(A, B, n, spacing)
                assert any(sum(a**m for a in A) != sum(b**m for b in B)
                           for m in range(degree+1))
                count += 1
    print("exact rational certificates", count, "adjacent first supports", adjacent,
          "nonempty tails", nonempty_tail)


def prime_omitted(value, above=1):
    p = above+1
    while value % p == 0 or any(p % d == 0 for d in range(2, isqrt(p)+1)):
        p += 1
    return p


@lru_cache(None)
def table(pattern, p, residue, q):
    transitions = {}
    for clock, flag, counter in product(range(p), (False, True), range(q)):
        offset = (clock-residue) % p
        for bit in "01":
            active = offset < len(pattern) and bit == pattern[offset] and (offset == 0 or flag)
            increment = active and offset == len(pattern)-1
            transitions[(clock, flag, counter), bit] = ((clock+1) % p, active,
                                                        (counter+increment) % q)
    assert len(transitions) == 4*p*q
    return transitions


def end_counter(transitions, word):
    state = (0, False, 0)
    for bit in word:
        state = transitions[state, bit]
    return state[2]


def check_separator(x, y, N):
    mismatch = next(j for j, (a,b) in enumerate(zip(x,y)) if a != b)
    if mismatch < 2*N:
        assert x[mismatch] != y[mismatch]
        return False
    v = x[mismatch-2*N+1:mismatch]
    w = next(w for w in (v+"0", v+"1") if all(w[p:] != w[:-p] for p in range(1,N)))
    sets = [[i for i in range(len(x)-len(w)+1) if word.startswith(w,i)] for word in (x,y)]
    A, B = sets
    assert A != B and all(b-a >= N for S in sets for a,b in zip(S,S[1:]))
    for m in range(len(set(A)^set(B))):
        D = sum(a**m for a in A) - sum(b**m for b in B)
        if D:
            break
    assert D != 0
    p = prime_omitted(abs(D), 2*N)
    ca, cb = (Counter(i%p for i in S) for S in sets)
    i = next(i for i in range(p) if ca[i] != cb[i])
    q = prime_omitted(abs(ca[i]-cb[i]))
    transitions = table(w, p, i, q)
    tx, ty = end_counter(transitions,x), end_counter(transitions,y)
    assert tx == ca[i]%q and ty == cb[i]%q and tx != ty
    return True


if __name__ == "__main__":
    check_certificates()
    tested = residue_cases = 0
    for n in range(2, 9):
        words = ["".join(w) for w in product("01", repeat=n)]
        for x, y in combinations(words,2):
            for N in range(1, min(n//2, 3)+1):
                residue_cases += check_separator(x,y,N)
                tested += 1
    print("word-pair/spacing checks", tested, "modular DFA branch", residue_cases)
