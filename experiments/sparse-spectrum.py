"""Exhaustive tests of factor witnesses for repeat-free words, and small DFA classes."""

import argparse
from itertools import combinations, product
from math import comb


def words(n):
    return ["".join(s) for s in product("01", repeat=n)]


def factors(word, k):
    return {word[i:i + k] for i in range(len(word) - k + 1)}


def accepts_factor(pattern, word):
    # Independently implement the complete occurrence automaton. At the terminal
    # state both letters are loops. Other states store the longest matched prefix.
    state = 0
    for bit in word:
        if state != len(pattern):
            candidate = pattern[:state] + bit
            state = max(i for i in range(min(len(candidate), len(pattern)) + 1)
                        if candidate.endswith(pattern[:i]))
    return state == len(pattern)


def verify_spectra(nmax):
    all_words = [w for n in range(nmax + 2) for w in words(n)]
    checked = 0
    print("n  witness-tests")
    for n in range(2, nmax + 1):
        local_tests = 0
        for k in range(1, n):
            spectra = {w: factors(w, k + 1) for w in all_words}
            primary_words = words(n)
            good = [w for w in primary_words if len(factors(w, k)) == n - k + 1]
            assert len(primary_words) - len(good) <= 2**(n-k) * comb(n-k+1, 2)
            for w in good:
                for v in all_words:
                    if v == w:
                        continue
                    diff = spectra[w] ^ spectra[v]
                    assert diff, (n, k, w, v)
                    # Exercise the DFA on one witness per word and target length,
                    # and every witness at small n.
                    if n <= 4 or v == "0" * len(v):
                        example = min(diff)
                        assert accepts_factor(example, w) != accepts_factor(example, v)
                    local_tests += 1
        print(n, local_tests)
        checked += local_tests
    print("ordered source/competitor/length tests", checked)


def verify_robustness(nmax):
    checked = 0
    histograms = 0
    for n in range(2, nmax + 1):
        for length in range(1, n):
            mask = (1 << length) - 1
            count = n - length + 1
            windows = [[(source >> j) & mask for j in range(count)]
                       for source in range(1 << n)]
            for i in range(count):
                for j in range(i):
                    histogram = [0] * (1 << length)
                    for sequence in windows:
                        histogram[sequence[i] ^ sequence[j]] += 1
                    assert set(histogram) == {1 << (n - length)}
                    histograms += 1
            # Test one positive local corruption radius, for all sources
            # passing the minimum-distance hypothesis, and all admissible masks.
            h = 1
            corruptions = [e for e, sequence in enumerate(windows)
                           if all(block.bit_count() <= h for block in sequence)]
            for u, sequence in enumerate(windows):
                if all((sequence[i] ^ sequence[j]).bit_count() > 2*h
                       for i in range(count) for j in range(i)):
                    for e in corruptions:
                        assert len(set(windows[u ^ e])) == count
                        checked += 1
    print("exact uniform XOR histograms", histograms)
    print("positive-radius corruptions checked", checked)


def one_edit_ball(word):
    result = {word}
    for i in range(len(word) + 1):
        for bit in "01":
            result.add(word[:i] + bit + word[i:])
        if i < len(word):
            result.add(word[:i] + word[i+1:])
            other = "1" if word[i] == "0" else "0"
            result.add(word[:i] + other + word[i+1:])
    return result


def verify_edit_matches(nmax):
    matches_checked = 0
    repeated_edit_tests = 0
    for n in range(3, nmax + 1):
        sources = words(n)
        edits = {w: one_edit_ball(w) for w in sources}
        for length in range(3, n + 1):
            m = length - 2
            lists = [idx for idx in combinations(range(n), m)
                     if idx[-1] - idx[0] + 1 <= length + 1]
            witnesses = set()
            for a in lists:
                for b in lists:
                    if not all(x < y for x, y in zip(a, b)):
                        continue
                    equal = {w for w in sources
                             if all(w[x] == w[y] for x, y in zip(a, b))}
                    assert len(equal) == 2**(n - m)
                    matches_checked += 1
                    witnesses.update(equal)
            for u in sources:
                for w in edits[u]:
                    if len(w) >= length and len(factors(w, length)) < len(w)-length+1:
                        assert u in witnesses, (u, w, length)
                        repeated_edit_tests += 1
    print("forward order-match probabilities verified", matches_checked)
    print("repeated-window edited words checked", repeated_edit_tests)


def class_profile(k, nmax):
    # Based reachable transition pairs on k states are counted up to relabeling
    # via a BFS order. This exact test retains smaller accessible graphs.
    graphs = []
    for r in range(1, k + 1):
        for transitions in product(range(r), repeat=2*r):
            queue = [0]
            for x in queue:
                for y in transitions[2*x:2*x+2]:
                    if y not in queue:
                        queue.append(y)
            if queue == list(range(r)):
                graphs.append(transitions)
    signatures = [tuple(0 for _ in graphs)]
    print("complete rooted graphs up to isomorphism", len(graphs))
    for n in range(1, nmax + 1):
        signatures = [tuple(g[2*s+b] for g,s in zip(graphs, signature))
                      for signature in signatures for b in range(2)]
        frequencies = {}
        for sig in signatures:
            frequencies[sig] = frequencies.get(sig, 0) + 1
        print("states", k, "length", n, "classes", len(frequencies), "singletons",
              sum(c == 1 for c in frequencies.values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--nmax", type=int, default=8)
    parser.add_argument("--dfa-states", type=int)
    parser.add_argument("--robustness", action="store_true")
    parser.add_argument("--edits", action="store_true")
    args = parser.parse_args()
    if args.dfa_states:
        class_profile(args.dfa_states, args.nmax)
    elif args.robustness:
        verify_robustness(args.nmax)
    elif args.edits:
        verify_edit_matches(args.nmax)
    else:
        verify_spectra(args.nmax)
