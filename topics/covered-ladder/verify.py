"""Independent exact check of the unrestricted ladder proof."""
import ast
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import re

from flint import fmpz_poly as Poly

HERE = Path(__file__).resolve().parent / 'lean'
ZERO, ONE, X = Poly(), Poly([1]), Poly([0, 1])


def subsets(edges):
    for count in range(len(edges) + 1):
        yield from combinations(edges, count)


def components(blocks):
    groups = []
    for block in blocks:
        block = set(block)
        disjoint = []
        for group in groups:
            if group & block:
                block |= group
            else:
                disjoint.append(group)
        groups = disjoint + [block]
    return groups


def transfer():
    matrix = []
    for old in [[], [{0}], [{0}, {1}], [{0, 1}]]:
        row = [ZERO] * 4
        for selection in subsets([(0, 2), (1, 3), (2, 3)]):
            groups = components([*old, *selection])
            new = [g & {2, 3} for g in groups if g & {2, 3}]
            closed = len(groups) - len(new)
            if not new:
                state = 0
            elif len(new) == 2:
                state = 2
            elif len(new[0]) == 1:
                state = 1
            else:
                state = 3
            row[state] += (-X) ** closed
        matrix.append(row)
    return matrix


def grid_row(n):
    edges = [(2*i, 2*i+1) for i in range(n)]
    edges += [(i, i+2) for i in range(2*(n-1))]
    counts = Counter(len(components(selection)) for selection in subsets(edges))
    return Poly([(-1)**i * counts[i] for i in range(n+1)])


def matmul(a, b):
    return [[sum((p*q for p, q in zip(row, column)), ZERO)
             for column in zip(*b)] for row in a]


def scale(a, scalar):
    return [[c * scalar for c in row] for row in a]


def add(a, b):
    return [[x+y for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]


def identity(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def det_i_minus_z(a):
    n = len(a)
    result = [ZERO] * (n+1)
    for permutation in permutations(range(n)):
        inversions = sum(permutation[i] > permutation[j]
                         for i, j in combinations(range(n), 2))
        coeffs = [(-1)**inversions * ONE]
        for i, j in enumerate(permutation):
            constant = ONE if i == j else ZERO
            coeffs = [p * constant - q * a[i][j]
                      for p, q in zip(coeffs + [ZERO], [ZERO] + coeffs)]
        result = [a+b for a, b in zip(result, coeffs)]
    return result


def list_defs(filename, prefix):
    source = (HERE / filename).read_text()
    return {int(index): Poly(ast.literal_eval(data)) for index, data in
            re.findall(rf'^(?:private )?def {prefix}(\d+) : Co := (\[[^\n]*\])$',
                       source, flags=re.MULTILINE)}


def check_intervals(name, p, points):
    # Homogeneous Horner evaluation at numerator and denominator.
    for left, right in zip(points, points[1:]):
        denominator = 4 + 4*X
        numerator = right + left*X
        transformed, power = ZERO, ONE
        for c in reversed(p.coeffs()):
            transformed = numerator * transformed + c * power
            power *= denominator
        transformed *= denominator
        assert transformed[0] > 0, (name, left, right, "constant")
        assert all(c >= 0 for c in transformed.coeffs()), (name, left, right, "coefficient")
    return len(points)-1


def bound(n):
    return [8, 8, 25, 25, 50, 50, 70][n] if n < 7 else 105


def main():
    matrix = transfer()
    assert matrix == [
        [ONE, 2*ONE, ONE, 4*ONE],
        [-X, 1-X, ONE, 2-2*X],
        [X**2, -2*X, ONE, (1-X)**2],
        [-X, 2*ONE, ZERO, 4-X],
    ]
    recurrence = [-2*(1+X)**3, (1+X)*(X**2+7), -11-3*X, 7-2*X]
    assert det_i_minus_z(matrix) == [ONE] + [-p for p in reversed(recurrence)]
    rows = [ONE]
    state = [[ONE], [-X], [X**2], [-X]]
    for _ in range(32):
        rows.append(state[0][0] + state[3][0])
        state = matmul(matrix, state)
    assert rows[:4] == [ONE, 1-X, 1-13*X+2*X**2, 1-80*X+44*X**2-3*X**3]
    for n in range(6):
        assert rows[n] == grid_row(n)
    for n in range(len(rows)-4):
        assert rows[n+4] == sum((p*q for p, q in zip(recurrence, rows[n:n+4])), ZERO)
    assert list_defs("FreeFinite.lean", "R") == dict(enumerate(rows[:32]))
    shift = identity(4)[1:] + [recurrence]
    pairs = list(combinations(range(4), 2))
    outer = [[shift[i][k]*shift[j][l]-shift[i][l]*shift[j][k]
              for k, l in pairs] for i, j in pairs]
    powers = [identity(6)]
    for _ in range(24):
        powers.append(matmul(powers[-1], outer))
    q = [ZERO] + [-p for p in det_i_minus_z(powers[4])[1:]]
    assert q[1] == Poly([467, 3304, 4576, -3568, -1393, 204, 382, 4, 8])
    assert list_defs("FreeBase.lean", "Q") == dict(enumerate(q[1:], 1))
    relation = powers[24]
    for j in range(1, 7):
        relation = add(relation, scale(powers[24-4*j], -q[j]))
    assert relation == [[ZERO]*6 for _ in range(6)]
    orbit = re.findall(r'private def v(\d+) : OrbitRow := ⟨(.*?)⟩',
                       (HERE/"FreeOrbit.lean").read_text(), flags=re.S)
    assert [int(n) for n, _ in orbit] == list(range(25))
    for n, entries in orbit:
        assert [Poly(ast.literal_eval(s)) for s in re.findall(r'\[[^\]]*\]', entries)] == powers[int(n)][0]

    b = [ZERO, 2*q[1]]
    for j in range(2, 7):
        b.append(5**j*q[j] + 3*q[1]*b[-1])
    g_matrix = [add(scale(powers[4+i], 5), scale(powers[i], -3*q[1]))
                for i in range(21)]
    growth_relation = add(scale(g_matrix[20], 5**5), scale(powers[0], -b[6]))
    for j in range(1, 6):
        growth_relation = add(growth_relation, scale(g_matrix[20-4*j], -5**(5-j)*b[j]))
    assert growth_relation == [[ZERO]*6 for _ in range(6)]
    d = [middle**2-first*last for first, middle, last in zip(rows, rows[1:], rows[2:])]
    g = [5*d[n+4] - 3*q[1]*d[n] for n in range(6, 26)]
    assert list_defs("FreeTables.lean", "B") == dict(enumerate(b[1:], 1))
    assert list_defs("FreeTables.lean", "T") == dict(enumerate(d[:10]))
    assert list_defs("FreeTables.lean", "G") == dict(enumerate(g, 6))

    intervals = 0
    expected = {}
    for j, interior in enumerate([[7], [6], [5, 6], [5, 6], [6], [6]], 1):
        expected[f"B{j}"] = (b[j], [0, *interior, 420])
    for n in range(10):
        interior = [] if n == 0 else [12 if n <= 6 else 10]
        expected[f"T{n}"] = (d[n], [0, *interior, 4*bound(n+1)])
    for n, p in enumerate(g, 6):
        expected[f"G{n}"] = (p, [0, 7 if n <= 7 else 6, 420])
    lean_intervals = re.findall(r': test (\d+) (\d+) (\w+) = true',
                                (HERE/"FreeTables.lean").read_text())
    assert lean_intervals == [(str(a), str(b), name) for name, (_, points) in expected.items()
                              for a, b in zip(points, points[1:])]
    for name, (p, points) in expected.items():
        intervals += check_intervals(name, p, points)

    signed_recurrence = [(-1)**j * recurrence[j](105) for j in range(4)]
    assert signed_recurrence == [-2382032, -1169392, -326, 203]
    u = [(-1)**n * p(105) for n, p in enumerate(rows[:5])]
    assert u == [1, 104, 20686, 2996174, 477480886]
    for n in range(1, 4):
        assert u[n+1] > 135*u[n] > 0
    assert (203-135)*135**3 > 326*135**2+1169392*135+2382032
    moving = [(-1)**n * rows[n](bound(n)) for n in range(7)]
    assert min(moving) > 0
    print(f"PASS: 32 Lean row lists, 25 Lean orbit vectors, 36 sign polynomials on {intervals} intervals.")
    print(f"Moving boundary values: {moving}")


if __name__ == "__main__":
    main()
