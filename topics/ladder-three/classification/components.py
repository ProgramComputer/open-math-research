"""Exact edge-subset enumeration via connectivity of the two boundary vertices."""
from collections import defaultdict
from functools import cache
from math import gcd


@cache
def transitions(state):
    # A one-entry state joins the old boundary. A two-entry state separates it.
    if len(state) == 1:
        original = [{0, 1}, {2}, {3}]
    else:
        original = [{0}, {1}, {2}, {3}]
    edges = [(0, 2), (1, 3), (2, 3)]
    result = []
    for mask in range(8):
        groups = [group.copy() for group in original]
        sizes = list(state) + [0, 0]
        for bit, (u, v) in enumerate(edges):
            if not mask & (1 << bit):
                continue
            a = next(i for i, group in enumerate(groups) if u in group)
            b = next(i for i, group in enumerate(groups) if v in group)
            sizes[a] += 1
            if a != b:
                groups[a].update(groups.pop(b))
                sizes[a] += sizes[b]
                sizes.pop(b)
        a = next(i for i, group in enumerate(groups) if 2 in group)
        b = next(i for i, group in enumerate(groups) if 3 in group)
        new = (sizes[a],) if a == b else (sizes[a], sizes[b])
        closed = sum(size > 0 for i, size in enumerate(sizes) if i not in (a, b))
        result.append((new, closed, max(sizes)))
    return result


def rows(cap, nmax):
    active = {(0, 0): [1], (1,): [1]}
    for n in range(1, nmax + 1):
        coefficients = [0] * (n + 1)
        for state, poly in active.items():
            shift = sum(size > 0 for size in state)
            for k, c in enumerate(poly):
                if c:
                    coefficients[k + shift] += c
        yield n, coefficients
        if n == nmax:
            break
        updated = defaultdict(lambda: [0] * (n + 1))
        for state, poly in active.items():
            for new, closed, maxsize in transitions(state):
                if maxsize <= cap:
                    target = updated[new]
                    for k, c in enumerate(poly):
                        if c:
                            target[k + closed] += c
        active = updated


def homogenized(coefficients, a, b):
    value, factor = 0, 1
    for c in reversed(coefficients):
        value = a * value + c * factor
        factor *= b
    return value


def laguerre_numerator(poly, a, b):
    first = [k * c for k, c in enumerate(poly) if k]
    second = [k * c for k, c in enumerate(first) if k]
    return homogenized(first, a, b) ** 2 - (
        homogenized(poly, a, b) * homogenized(second, a, b)
    )


def witness_grid():
    yield -4, 1
    for den in (1, 2, 4, 8, 16, 32, 64):
        for num in range(1, 20 * den + 1):
            if gcd(num, den) == 1:
                yield -num, den


def check_witnesses():
    for cap in range(7, 39):
        for n, poly in rows(cap, 16):
            if n < 6:
                continue
            for a, b in witness_grid():
                value = laguerre_numerator(poly, a, b)
                if value < 0:
                    print(cap, n, a, b, value, poly, flush=True)
                    break
            else:
                continue
            break
        else:
            raise RuntimeError(f"No witness for cap {cap}")


if __name__ == "__main__":
    check_witnesses()
