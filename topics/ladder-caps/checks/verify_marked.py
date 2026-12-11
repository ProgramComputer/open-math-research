"""Cross-check the marked transfer against edge-subset enumeration."""

from collections import defaultdict
from itertools import product


def brute(length, t):
    edges = [(2 * col, 2 * col + 1) for col in range(length)]
    edges += [(vertex, vertex + 2) for vertex in range(2 * length - 2)]
    result = defaultdict(int)
    free = 0
    for bits in product((0, 1), repeat=len(edges)):
        selected = [edge for bit, edge in zip(bits, edges) if bit]
        parent = list(range(2 * length))

        def root(vertex):
            while parent[vertex] != vertex:
                vertex = parent[vertex]
            return vertex

        for first, second in selected:
            parent[root(first)] = root(second)
        sizes = defaultdict(int)
        for first, _ in selected:
            sizes[root(first)] += 1
        free += t ** len(sizes)
        for size in sizes.values():
            result[size] += t ** (len(sizes) - 1)
        result[0] += sum(root(vertex) not in sizes for vertex in range(2 * length)) * t ** len(sizes)
    return free, result


def multiply(row, matrix):
    return tuple(sum(a * b for a, b in zip(row, col)) for col in zip(*matrix))


def dot(row, vec):
    return sum(a * b for a, b in zip(row, vec))


def transfer(length, u, t):
    M = [
        (1, 2, 1, 4),
        (t, 1 + t, 1, 2 + 2 * t),
        (t * t, 2 * t, 1, (1 + t) ** 2),
        (t, 2, 0, 4 + t),
    ]
    T = [
        (u, u, u * u, u),
        (u * t, u, u * u * t, u * t),
        (2 * u, 0, 3 * u * u + u ** 3, 2 * u),
        (0, 0, u ** 3, u * u),
    ]
    R = [
        (2, 2, u, 1),
        (2 * t, 1 + t, u * t, t),
        (2 * t * t, 2 * t, u * t * t, t * t),
        (2 * t, 2, u * t, t),
    ]
    X = [(1, 1, 0, 2), (t, 1, 0, t + 1), (1, 0, 0, 1), (0, 0, 0, 0)]
    V = (1, t, t * t, t)
    a0 = (2, 0, u, 1)
    b0 = (1, t, 1, 0)
    B = (1, 0, 0, 1)

    free = [None, B]
    for _ in range(2, length + 1):
        free.append(multiply(free[-1], M))

    marked = 0
    for p in range(length):
        mid = a0 if p == 0 else multiply(free[p], R)
        for span in range(1, length - p + 1):
            q = length - p - span
            if q == 0:
                marked += dot(mid, b0)
            else:
                last = multiply(mid, X)
                for _ in range(q - 1):
                    last = multiply(last, M)
                marked += dot(last, V)
            mid = multiply(mid, T)
    return dot(free[-1], V), marked


for n in range(1, 7):
    for t in range(-3, 4):
        free, coefficients = brute(n, t)
        for u in range(3 * n - 1):
            marked = sum(count * u ** degree for degree, count in coefficients.items())
            assert transfer(n, u, t) == (free, marked), (n, u, t)
print("exact marked and free polynomials agree with direct subsets through six columns")
