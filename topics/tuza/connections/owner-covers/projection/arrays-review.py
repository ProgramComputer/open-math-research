"""Independent checks of the array proof. Run with Python 3.10+ and -B."""
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction
from functools import cache
from io import StringIO
from itertools import combinations, permutations, product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

# A vertex is a pair (row, column). Every edge is an unordered pair of vertices.
I = range(4)
V = tuple(permutations(I, 2))


def edges(vertices):
    return frozenset(frozenset(pair) for pair in combinations(vertices, 2))


def triangles(graph):
    vertices = frozenset().union(*graph)
    return {edges(t) for t in combinations(vertices, 3) if edges(t) <= graph}


def sealed(graph, diagonals, faces):
    # A sealed diagonal lies in exactly the two triangles of its own square.
    return all(d in graph and sum(d in t for t in faces) == 2
               for q in diagonals for d in q)


rows = [edges(v for v in V if v[0] == i) for i in I]
columns = [edges(v for v in V if v[1] == i) for i in I]
squares = []
options = []
labels = {}
for i, h in combinations(I, 2):
    c, d = sorted(set(I) - {i, h})
    square = edges(((i, c), (i, d), (h, c), (h, d)))
    squares.append(square)
    horizontal = square & (rows[i] | rows[h])
    vertical = square & (columns[c] | columns[d])
    options.append((square - horizontal - vertical, vertical))
    for e in vertical:
        col, = {v[1] for v in e}
        labels[e] = ((c, d), col)

graph = frozenset().union(*squares)
internal = set().union(*(triangles(q) for q in squares))
family = triangles(graph)
diagonals = [q[0] for q in options]


def geometry():
    assert len(V) == 12 and len(graph) == 36 and len(labels) == 12
    assert len(internal) == 24 and len(family) == 32
    assert family == internal | set(rows) | set(columns)
    possible = [list(o) for o in product(*options) if sealed(graph, o, family)]
    assert possible == [diagonals]
    missing = edges(V) - graph
    assert len(missing) == 30
    for e in missing:
        extension = graph | {e}
        assert not sealed(extension, diagonals, triangles(extension))
    print("Geometry: 1/64 orientations, 30/30 missing edges forbidden, 32 triangles")


def packing_oracle(tris):
    """Maximum packing by deletion or retention of one triangle, with caching."""
    ts = tuple(tris)
    stars = {e: sum(1 << i for i, t in enumerate(ts) if e in t)
             for e in frozenset().union(*ts)}
    closed = []
    for t in ts:
        a, b, c = t
        closed.append(stars[a] | stars[b] | stars[c])

    @cache
    def best(avail):
        if not avail:
            return 0
        i = (avail & -avail).bit_length() - 1
        keep = 1 + best(avail & ~closed[i])
        if (avail & closed[i]).bit_count() <= 2:
            # With at most one competitor, this triangle can always replace it.
            return keep
        return max(keep, best(avail ^ (1 << i)))

    def maximum(forbidden):
        avail = (1 << len(ts)) - 1
        for e in forbidden:
            avail &= ~stars[e]
        return best(avail)

    return maximum


def subsets(items):
    items = tuple(items)
    return (frozenset(s) for k in range(len(items) + 1) for s in combinations(items, k))


def local_scores():
    maximum = packing_oracle(family)
    gains = {occupied: maximum(occupied) - 6 for occupied in subsets(labels)}
    assert len(gains) == 4096
    for occupied, value in gains.items():
        assert all(gains[occupied - {e}] >= value for e in occupied)
    print("Physical-edge scores:", sorted(Counter(gains.values()).items()))
    return gains


def exact_means(gains):
    # Enumerate all sets of repeated columns. Outcome weights are attached
    # directly to physical occupancy patterns consistent with a repeated column.
    expected = [Fraction(p, q) for p, q in [
        (237706, 177147), (3136, 2187), (9886, 6561), (376, 243), (14, 9)]]
    for repeated in subsets(I):
        m = 12 - 2 * len(repeated)
        distribution = Counter()
        patterns = 0
        for occupied, value in gains.items():
            counts = [len(columns[i] & occupied) for i in repeated]
            if any(n in (1, 2) for n in counts):
                continue
            patterns += 1
            successes = len(occupied) - 2 * counts.count(3)
            distribution[value] += 2 ** (m - successes)
        assert patterns == 2**m and sum(distribution.values()) == 3**m
        mean = Fraction(sum(v * n for v, n in distribution.items()), 3**m)
        assert mean == expected[len(repeated)]
    assert min(expected) - Fraction(4, 3) == Fraction(1510, 177147)
    print("All 16 repeated-column sets:", ", ".join(map(str, expected)))
    return expected


def compare_submitted(gains, expected):
    # Only this comparison uses the submitted script.
    folder = Path(__file__).resolve().parent
    output = StringIO()
    with redirect_stdout(output):
        submitted = run_path(str(folder / "array-check.py"))
    if (folder / "array-check.log").is_file():
        assert output.getvalue() == (folder / "array-check.log").read_text()
    assert output.getvalue().splitlines() == [
        f"{j} repeated columns: {v}" for j, v in enumerate(expected)]
    for occupied, value in gains.items():
        assert submitted["score"]({labels[e] for e in occupied}) == value
    print("Submitted scores agree at all 4,096 patterns")


def local_maximality(gains):
    # Check the necessary single-array restrictions derived in the review.
    for both in combinations(I, 2):
        # Remove columns labeled by both and the complementary two rows.
        freed = columns[both[0]] | columns[both[1]]
        freed = freed.union(*(rows[i] for i in I if i not in both))
        rest = graph - freed - frozenset().union(*diagonals)
        assert sum(any(t <= q and not t & rest for t in internal)
                   for q in squares) == 5
    counts = []
    for j in range(5):
        occupied_by_columns = frozenset().union(*columns[:j])
        others = frozenset(labels) - occupied_by_columns
        allowed = {o for o, f in gains.items() if not o & occupied_by_columns
                   and 6 + f <= 4 + j}
        counts.append(len(allowed))
        for o in subsets(others):
            missing = others - o
            bad_squares = [q for q in squares if missing & q]
            pairwise_disjoint = all(not frozenset().union(*q).intersection(
                frozenset().union(*r)) for q, r in combinations(bad_squares, 2))
            predicted = (j == 0 and pairwise_disjoint) or (
                j == 1 and len(missing) <= 1
                and all(q & columns[0] for q in bad_squares))
            assert (o in allowed) == predicted
    assert counts == [46, 4, 0, 0, 0]
    print("Occupancy patterns passing the local replacement test:", counts)


def cover():
    q = squares[0]
    vertices = tuple(frozenset().union(*q))
    repairs = Counter()
    for bits in product((0, 1), repeat=4):
        color = dict(zip(vertices, bits))
        bought = {e for e in q - diagonals[0] if len({color[v] for v in e}) == 1}
        missed = {t for t in triangles(q) if not t & bought}
        cost = min(len(s) for s in subsets(q) if all(t & s for t in missed))
        repairs[len(missed), cost] += 1
    assert repairs == {(0, 0): 6, (1, 1): 8, (4, 2): 2}
    print("Cut outcomes by (missed faces, repair cost):", sorted(repairs.items()))


def examples(gains):
    # A page has its own new tip and uses just its original column side.
    for j in range(5):
        occupants = frozenset().union(*columns[j:])
        pages = {edges(e | {(4, i)}) for i, e in enumerate(occupants)}
        packed = set(rows) | set(columns[:j]) | pages
        extended = graph.union(*pages)
        tris = triangles(extended)
        assert tris == family | pages
        assert sealed(extended, diagonals, tris)
        support = frozenset().union(*packed)
        assert len(support) == 3 * len(packed)
        assert packed <= tris - internal
        assert all(t <= support for t in tris - internal)
        assert all(q - d <= support for q, d in zip(squares, diagonals))
        # Force all pages. Each page conflicts with others only along its
        # column side, so inserting it discards at most one other triangle.
        b = len(pages) + 6 + gains[occupants]
        assert b == packing_oracle(tris)(set())
        assert b - len(packed) == int(j >= 2)
        print(f"j={j}: exterior choice {len(packed)}, true maximum {b}")


if __name__ == "__main__":
    geometry()
    scores = local_scores()
    means = exact_means(scores)
    cover()
    local_maximality(scores)
    examples(scores)
    compare_submitted(scores, means)
