"""Blind cap-five review with exact arithmetic. Requires python-flint."""

import ast
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import re

from flint import fmpz, fmpz_mat, fmpz_poly as Poly


ONE = Poly([1])
X = Poly([0, 1])
POWERS = (ONE, -X, X**2)
VERTICAL = (2, 3)
NEW_EDGES = ((0, 2), (1, 3), VERTICAL)
SOURCE = Path(__file__).resolve().parent / "lean"


class Components:
    def __init__(self, vertices):
        self.parent = list(range(vertices))
        self.edges = [0] * vertices

    def root(self, vertex):
        while self.parent[vertex] != vertex:
            vertex = self.parent[vertex]
        return vertex

    def add(self, u, v):
        a, b = self.root(u), self.root(v)
        if a != b:
            self.parent[b] = a
            self.edges[a] += self.edges[b]
        self.edges[a] += 1
        return self.edges[a]


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def brute_force(n):
    """Scan all 2^(3*n-2) graph edge subsets by components."""
    rails = [(v, v + 2) for v in range(2*n - 2)]
    rungs = [(v, v + 1) for v in range(0, 2*n, 2)]
    counts = [0] * (n + 1)
    for selected in subsets(rails + rungs):
        components = Components(2*n)
        if all(components.add(*edge) <= 5 for edge in selected):
            count = sum(
                vertex == parent and components.edges[vertex] > 0
                for vertex, parent in enumerate(components.parent)
            )
            counts[count] += (-1)**count
    return Poly(counts)


def extend(state):
    """Keep top and bottom distinguished. Build the partition with merges."""
    sizes, joint = state
    for selected in subsets(NEW_EDGES):
        components = Components(4)
        components.edges[:2] = sizes
        if joint:
            components.parent[1] = 0
        if not all(components.add(*edge) <= 5 for edge in selected):
            continue
        top, bottom = (components.root(v) for v in VERTICAL)
        closed = sum(
            (components.parent[v] == v and
             components.edges[v] > 0 and v not in (top, bottom))
            for v in range(4)
        )
        new_sizes = (components.edges[top], 0 if top == bottom else components.edges[bottom])
        yield (new_sizes, top == bottom), POWERS[closed]


def advance(vector, transitions):
    next_vector = defaultdict(Poly)
    for state, weight in vector.items():
        for destination, factor in transitions[state]:
            next_vector[destination] += weight * factor
    return dict(next_vector)


def close(vector):
    return sum((p * POWERS[sum(size > 0 for size in sizes)]
                for (sizes, _), p in vector.items()), Poly())


def matched_lists(filename, section):
    source = (SOURCE / filename).read_text().split(section, 1)[1].split("\ndef ", 1)[0]
    return [Poly(ast.literal_eval(raw)) for raw in re.findall(r"=> (\[.*\])", source)]


def counting_polynomials(lags):
    start = {((0, 0), False): ONE, ((1, 0), True): ONE}
    transitions = {}
    todo = list(start)
    while todo:
        state = todo.pop()
        if state not in transitions:
            transitions[state] = list(extend(state))
            todo.extend(destination for destination, _ in transitions[state])
    assert len(transitions) == 41

    orbit = [start]
    rows = [ONE, close(start)]
    for _ in range(431):
        new = advance(orbit[-1], transitions)
        orbit.append(new)
        rows.append(close(new))
    assert len(rows) == 433
    for n in range(1, 8):
        assert brute_force(n) == rows[n], n
    assert rows[:21] == matched_lists("FiveData.lean", "def initial ")
    assert sum((lags[j-1] * rows[21-j] for j in range(1, 22)), Poly()) == rows[21]

    # A single polynomial row-vector identity propagates through this transfer.
    for state in transitions:
        rhs = sum((lag * orbit[20-j].get(state, Poly())
                   for j, lag in enumerate(lags)), Poly())
        assert orbit[21].get(state, Poly()) == rhs, state
    print("41-state oriented transfer, brute force at n=1..7, and all-width scalar recurrence passed.", flush=True)
    return rows


def exterior_traces(lags):
    """Take traces by summing diagonal minors of actual companion powers."""
    size = len(lags)
    pairs = list(combinations(range(size), 2))
    power = [[ONE if i == j else Poly() for j in range(size)] for i in range(size)]
    traces = [Poly([len(pairs)])]
    for _ in range(420):
        last_row = [
            sum((lags[j-1] * power[-j][i] for j in range(1, size+1)), Poly())
            for i in range(size)
        ]
        power = power[1:] + [last_row]
        trace = sum((power[i][i] * power[j][j] - power[i][j] * power[j][i]
                     for i, j in pairs), Poly())
        traces.append(trace)
    return traces


def exterior_table(path, stride):
    source = path.read_text()
    start = source.index(":= [", source.index(f"def coeff{stride}Data")) + 3
    end = source.index(f"\ndef coeff{stride} ", start)
    table = source[start:end].strip()
    named = {
        name: ast.literal_eval(value)
        for name, value in re.findall(r"^private def (a[12]_\d+) : Co := (\[.*\])$", source, re.M)
    }
    if named:
        references = [name.strip() for name in table[1:-1].split(",")]
        assert references == [f"a{stride}_{j}" for j in range(210)]
        return [named[name] for name in references]
    return ast.literal_eval(table)


def exterior_lags(traces, stride):
    lags = [Poly(coefficients) for coefficients in exterior_table(SOURCE / "FiveLags.lean", stride)]
    assert len(lags) == 210
    for j, lag in enumerate(lags, 1):
        weighted = sum((lags[i-1] * traces[(j-i)*stride] for i in range(1, j)), Poly())
        assert j * lag == traces[j*stride] - weighted, (stride, j)
    print(f"All exterior characteristic lags checked at stride {stride} via principal minors.", flush=True)
    return lags


def verify_reflected_product(once, twice):
    """Check the stride-two annihilator as a product in ZZ[x][z]."""
    p = [-coefficient for coefficient in reversed(once)] + [ONE]
    q_half = [-coefficient for coefficient in reversed(twice)] + [ONE]
    reflected = [(-1)**j * p_j for j, p_j in enumerate(p)]
    degree = len(p) - 1
    p_mass = [sum(abs(c) for c in p_j) for p_j in p]
    for n in range(2*degree+1):
        lo, hi = max(0, n-degree), min(degree, n)
        expected = q_half[n//2] if n % 2 == 0 else Poly()
        actual = sum((reflected[j] * p[n-j] for j in range(lo, hi+1)), Poly())
        assert actual == expected, n
        error_mass = sum(p_mass[j] * p_mass[n-j] for j in range(lo, hi+1))
        error_mass += sum(abs(c) for c in expected)
        assert error_mass < 2**225, n
    print("All 421 reflected-product coefficients and packing mass bounds passed.", flush=True)


def verify_sign(p, region):
    """Expand by translating about the lower endpoint and reversing."""
    a, b, c, d = region
    degree = p.degree()
    assert degree >= 0 and b > 0 and d > 0 and b*c >= a*d
    scaled = Poly([coefficient * fmpz(b)**(degree-i) for i, coefficient in enumerate(p)])
    about_left = scaled(Poly([a, 1]))
    cross = fmpz(b*c - a*d)
    reverse = Poly([about_left[degree-i] * cross**(degree-i) for i in range(degree+1)])
    certificate = reverse(Poly([d, b]))
    assert certificate[0] > 0 and all(coefficient >= 0 for coefficient in certificate)


def endpoint_table(name):
    source = (SOURCE / "FiveBoundaryData.lean").read_text()
    section = source.split("def " + name + " ", 1)[1].split("\ndef ", 1)[0]
    return [int(value) for value in re.findall(r"\| \d+ => (-?\d+)", section)]


def verify_boundary(lags, rows, early_regions):
    for n, (_, upper) in enumerate(early_regions, 1):
        assert (-1)**n * rows[n](upper) > 0
    size = len(lags)
    signed_lags = [(-1)**j * lag(108) for j, lag in enumerate(lags, 1)]
    companion = fmpz_mat([[int(i+1 == j) for j in range(size)]
                          for i in range(size-1)] + [signed_lags[::-1]])
    characteristic = (companion**3).charpoly()
    assert characteristic.degree() == 21 and characteristic[21] == 1
    stride_lags = [-characteristic[size-i] for i in range(1, size+1)]
    assert signed_lags == endpoint_table("signedLags108")
    assert stride_lags == endpoint_table("strideLags108")
    growth = 3_189_864
    g = -1
    transformed_lags = []
    for lag in stride_lags:
        g = lag + growth*g
        assert g > 0
        transformed_lags.append(g)
    assert transformed_lags == endpoint_table("posLags108")
    values = [(-1)**n * p(108) for n, p in enumerate(rows[:84])]
    assert values == endpoint_table("values108")
    assert all(value > 0 for value in values[:66])
    assert all(u > growth*v for u, v in zip(values[3:66], values))
    print("All endpoint signs, initial signed growth tests, and stride-three lag signs passed.", flush=True)


def main():
    assert __debug__
    lags = matched_lists("FiveData.lean", "def lagCoeffs ")
    assert len(lags) == 21
    rows = counting_polynomials(lags)
    det = [Poly()] + [current**2 - left*right
                      for left, current, right in zip(rows, rows[1:], rows[2:])]
    early_regions = [(2, 2), (7, 7), (13, 13), (19, 19), (21, 26), (17, 32), (24, 37)]
    verify_boundary(lags, rows, early_regions)
    count = 0
    for n, (middle, upper) in enumerate(early_regions, 1):
        verify_sign(det[n], (0, 1, middle, 1))
        count += 1
        if upper != middle:
            verify_sign(det[n], (middle, 1, upper, 1))
            count += 1
    traces = exterior_traces(lags)
    regions = {
        1: [((8, 1, 108, 1), 128*X, 8*X**4)],
        2: [((0, 1, 1, 16), 1280*X, 192*X),
            ((1, 16, 3, 1), Poly(), 480000*X**3),
            ((3, 1, 8, 1), Poly(), 480000*X**3)],
    }
    lag_tables = {k: exterior_lags(traces, k) for k in regions}
    verify_reflected_product(lag_tables[1], lag_tables[2])
    for k, patches in regions.items():
        coefficients = lag_tables[k]
        for region, r, s in patches:
            previous, current = Poly(), -ONE
            for j, a in enumerate(coefficients, 1):
                previous, current = current, 16**j*a + r*current + 16*s*previous
                verify_sign(current, region)
                count += 1
            for n in range(8, 8+212*k):
                test = 16*det[n]
                if n >= 8+2*k:
                    test -= r*det[n-k] + s*det[n-2*k]
                verify_sign(test, region)
                count += 1
            print(f"All segment signs checked on {region} at stride {k}.", flush=True)
    assert count == 2334
    print(f"Independent exact review verified {count} polynomial signs.")


if __name__ == "__main__":
    main()
