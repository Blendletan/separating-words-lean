"""Finite checks for proofs/order-cover.md. Standard-library Python 3.9+."""

from bisect import bisect_right
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, groupby, permutations, product
from math import comb, exp, floor, isqrt, lcm, log


def permutation_orders(k):
    def partition_orders(remaining, minimum, order):
        yield order
        for cycle in range(minimum, remaining + 1):
            yield from partition_orders(remaining - cycle, cycle, lcm(order, cycle))

    return set(partition_orders(k, 2, 1))


def brute_orders(k):
    orders = set()
    for perm in permutations(range(k)):
        seen = set()
        order = 1
        for point in range(k):
            if point in seen:
                continue
            length = 0
            while point not in seen:
                seen.add(point)
                point = perm[point]
                length += 1
            order = lcm(order, length)
        orders.add(order)
    return orders


def divisors_of_exponent(k):
    divisors = {1}
    for p in range(2, k + 1):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        powers = [1]
        while powers[-1] * p <= k:
            powers.append(powers[-1] * p)
        divisors = {d * s for d in divisors for s in powers}
    return sorted(divisors)


def min_max_entry(k, rows):
    orders = permutation_orders(k)
    if k <= 7:
        assert orders == brute_orders(k)
    maximal = sorted(s for s in orders if not any(t != s and t % s == 0 for t in orders))
    # Replacing a cover integer by gcd(d, exponent) preserves its covered orders.
    divisors = divisors_of_exponent(k)
    masks = [sum(1 << i for i, q in enumerate(maximal) if d % q == 0) for d in divisors]
    target = (1 << len(maximal)) - 1

    def cover(prefix):
        candidates = set(masks[:prefix])
        candidates = [a for a in candidates if not any(a != b and a | b == b for b in candidates)]

        @lru_cache(None)
        def visit(missing, left):
            if missing == 0:
                return True
            if left == 0:
                return False
            bit = missing & -missing
            return any(visit(missing & ~mask, left - 1) for mask in candidates if mask & bit)

        return visit(target, rows)

    left, right = 0, len(divisors)
    while right - left > 1:
        mid = (left + right) // 2
        if cover(mid):
            right = mid
        else:
            left = mid
    assert cover(right) and not cover(right - 1)
    return divisors[right - 1]


def free_product_form(word, q):
    stack = []
    for letter in word:
        exponent = 1
        if stack and stack[-1][0] == letter:
            exponent += stack.pop()[1]
        if exponent % q:
            stack.append((letter, exponent % q))
    return tuple(stack)


def check_run_cover():
    pairs = 0
    for q in range(2, 8):
        for length in range(1, 10):
            classes = {}
            for word in product((0, 1), repeat=length):
                classes.setdefault(free_product_form(word, q), []).append(word)
            for words in classes.values():
                for u, v in combinations(words, 2):
                    mismatch = next(i for i in range(length) if u[i] != v[i])
                    lengths = {
                        sum(1 for _ in run)
                        for w in (u[mismatch:], v[mismatch:])
                        for _, run in groupby(w)
                    }
                    assert any(size % q == 0 for size in lengths)
                    pairs += 1
    print(f"Run-length cover implication verified on {pairs} equal-form pairs for q=2..7, lengths 1..9")


def prime_table(limit):
    bits = bytearray(b"\1") * (limit + 1)
    bits[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if bits[p]:
            bits[p*p::p] = b"\0" * ((limit - p*p) // p + 1)
    return [p for p in range(2, limit + 1) if bits[p]]


def check_hypergeometric_bound():
    total = 0
    for pop in range(1, 36):
        for eligible in range(1, pop + 1):
            for drawn in range(1, eligible + 1):
                exact = Fraction(comb(eligible, drawn), comb(pop, drawn))
                effective = Fraction(2*eligible - drawn + 1, 2*pop - drawn + 1)
                assert exact <= effective**drawn
                total += 1
    print(f"Hypergeometric midpoint bound passed on {total} exact triples, populations 1..35")


def entropy_obstruction(h, b, primes, segments):
    # Bin j consists of primes in ((j-1)*b/segments, j*b/segments].
    # All cost and population checks use exact integers.
    total = weighted_log = cost = 0
    for j in range(2, 8 * segments + 1):
        low = (j - 1) * b // segments
        high = j * b // segments
        left, right = bisect_right(primes, low), bisect_right(primes, high)
        count = floor(h / segments * exp(-j / segments))
        if not count:
            continue
        assert right - left >= count
        cost += count * high
        total += count
        weight = (right - left) * log(primes[left])
        weighted_log += count * log(weight / count)
    assert cost <= h * b
    # Weighted AM-GM with weight = number of primes times least prime log.
    # If r≤exp(h), then max log d ≥ total*exp((weighted_log-h)/total).
    return total * exp((weighted_log - h) / total) / b


if __name__ == "__main__":
    print("Exact minimum largest cover integer, rows r=1,2,3,4")
    for degree in range(4, 17):
        print(degree, [min_max_entry(degree, r) for r in range(1, 5)])
    check_run_cover()
    check_hypergeometric_bound()
    print("Finite lower-bound coefficient relative to k/h, displayed in floating point")
    primes = prime_table(8 * 2_000_000)
    for h, b in [(100, 320_000), (1000, 800_000), (10_000, 2_000_000)]:
        coefficient, segments = max(
            (entropy_obstruction(h, b, primes, m), m) for m in range(2, 26)
        )
        print(f"k={h*b}, log(r)<={h}, segments/unit={segments}, coefficient={coefficient:.6f}")
