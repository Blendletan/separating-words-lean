"""Check the powered-letter password construction using explicit transformations."""

from itertools import product
from math import gcd


def advance(password, matched, symbol):
    history = password[:matched] + (symbol,)
    for size in range(min(len(history), len(password)), 0, -1):
        if history[-size:] == password[:size]:
            return size
    return 0


def maps(modulus, password):
    sink = len(password) * modulus
    first, second = [], []
    for state in range(sink):
        level, offset = divmod(state, modulus)
        first.append(level * modulus + (offset + 1) % modulus)
        new_level = advance(password, level, offset) if offset else level
        second.append(new_level * modulus)
    return first + [sink], second + [sink]


def strong_maps(modulus, password):
    """Base state t is the anchor. The last digit switches its role."""
    anchor, switch = len(password), modulus - 1
    first, second = [], []
    for level in range(anchor + 1):
        for offset in range(modulus):
            first.append(level * modulus + (offset + 1) % modulus)
            if offset == 0:
                target = level
            elif offset == switch:
                target = 0 if level == anchor else anchor
            elif level == anchor:
                target = anchor
            else:
                target = advance(password, level, offset)
            second.append(target * modulus)
    return first, second


def power(mapping, exponent):
    result = list(range(len(mapping)))
    for _ in range(exponent):
        result = [mapping[state] for state in result]
    return result


def decode(word, modulus, exponent):
    residue = 0
    result = []
    for symbol in word:
        if symbol == 0:
            residue = (residue + exponent) % modulus
        else:
            if residue:
                result.append(residue)
            residue = 0
    return tuple(result)


def all_inputs(modulus, max_length, exponent):
    for size in range(max_length + 1):
        for word in product(range(2), repeat=size):
            digits = decode(word, modulus, exponent)
            yield word, digits


def check(modulus, width, max_length, exponent):
    assert gcd(modulus, exponent) == 1
    inputs = list(all_inputs(modulus, max_length, exponent))
    passwords = list(product(range(1, modulus), repeat=width))
    for password in passwords:
        first, second = maps(modulus, password)
        assert power(second, 2) == second
        alphabet = power(first, exponent), power(second, exponent)
        sink = len(first) - 1
        for word, digits in inputs:
            state = 0
            for symbol in word:
                state = alphabet[symbol][state]
            expected = any(digits[i : i + width] == password
                           for i in range(len(digits) - width + 1))
            assert (state == sink) == expected, (password, word, digits, state)
        # Explicitly reset from *every* starting state using the password.
        reset = [1]
        for digit in password:
            turns = (digit * pow(exponent, -1, modulus)) % modulus
            reset.extend([0] * turns + [1])
        for start in range(sink + 1):
            state = start
            for symbol in reset:
                state = alphabet[symbol][state]
            assert state == sink
    print(f"p={modulus}, t={width}, L={exponent}, n<={max_length}: "
          f"{len(inputs) * len(passwords)} password/word pairs passed")


def check_strong(modulus, width, max_length, exponent):
    inputs = list(all_inputs(modulus, max_length, exponent))
    passwords = list(product(range(1, modulus - 1), repeat=width))
    for password in passwords:
        first, second = strong_maps(modulus, password)
        alphabet = power(first, exponent), power(second, exponent)
        assert power(second, 2) == second
        for start in range(len(first)):
            reached, todo = {start}, [start]
            while todo:
                state = todo.pop()
                for mapping in alphabet:
                    target = mapping[state]
                    if target not in reached:
                        reached.add(target)
                        todo.append(target)
            assert len(reached) == len(first)
        for word, digits in inputs:
            empty, anchor = 0, width * modulus
            for symbol in word:
                empty, anchor = alphabet[symbol][empty], alphabet[symbol][anchor]
            contains = any(digits[i : i + width] == password
                           for i in range(len(digits) - width + 1))
            assert (empty == anchor) == contains, (password, word, digits)
        reset = [1]
        for digit in password:
            turns = (digit * pow(exponent, -1, modulus)) % modulus
            reset.extend([0] * turns + [1])
        image = list(range(len(first)))
        for symbol in reset:
            image = [alphabet[symbol][q] for q in image]
        assert len(set(image)) == 1
    print(f"strong p={modulus}, t={width}, L={exponent}, n<={max_length}: "
          f"{len(inputs) * len(passwords)} pair/word tests passed")


if __name__ == "__main__":
    for p, t, max_n, L in [(3, 3, 12, 1), (3, 3, 12, 2),
                            (5, 2, 11, 3), (7, 2, 10, 4)]:
        check(p, t, max_n, L)
    for spec in [(5, 2, 12, 2), (7, 2, 11, 3), (5, 3, 10, 1)]:
        check_strong(*spec)
