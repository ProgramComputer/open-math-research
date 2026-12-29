"""Independent finite checks for the 1,255-player construction.

Run with Python 3.10 or later. This file uses no code from the proposed
checker. The proof that the cases exhaust all colorings is in the review.
"""
from collections import Counter
from itertools import permutations, product

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled.")

part_sizes = (20, 6, 20, 4, 5, 400, 400, 400)
labels = [(group, i) for group, size in enumerate(part_sizes) for i in range(size)]
V = range(len(labels))


def related(p, q):
    """Membership predicate on ordered pairs of numbered players."""
    (group, i), (other, j) = sorted((labels[p], labels[q]))
    if group == other:
        return False
    if group >= 5:
        return True
    if other >= 5:
        return other == 7 and j < (50, 19, 50, 1, 50)[group]
    if group == 0:
        return True
    if group == 1:
        return other != 3 or (i - j) % 2 == 0
    if group == 2:
        return other == 4 and (i - j) % 5 == 0
    return group == 3 and other == 4


N = [tuple(q for q in V if related(p, q)) for p in V]
assert len(V) == 1255 and sum(map(len, N)) == 2 * 483270
seen = {0}
todo = [0]
while todo:
    for q in N[todo.pop()]:
        if q not in seen:
            seen.add(q)
            todo.append(q)
assert len(seen) == len(V)

for p, (group, index) in enumerate(labels):
    assert p not in N[p]
    if group < 5:
        counts = Counter(labels[q][0] for q in N[p])
        assert tuple(counts[k] for k in range(8)) == (
            (0, 6, 20, 4, 5, 0, 0, 50),
            (20, 0, 20, 2, 5, 0, 0, 19),
            (20, 6, 0, 0, 1, 0, 0, 50),
            (20, 3, 0, 0, 5, 0, 0, 1),
            (20, 6, 4, 4, 0, 0, 0, 50),
        )[group]
    else:
        core_neighbors = sum(q < 55 for q in N[p])
        assert len(N[p]) - core_neighbors == 800
        assert core_neighbors == (0 if group < 7 or index >= 50 else
                                  45 if index >= 19 else 51 if index >= 1 else 55)
print("Connected graph, 1,255 vertices, 483,270 edges, all neighbor counts passed.")


def partitions(n):
    """All triples of nonnegative counts summing to n."""
    for r in range(n + 1):
        for g in range(n + 1 - r):
            yield r, g, n - r - g


# If two committed colors appear in Z, relax X and Y independently.
# Each of X and Y contains at least 290 players of the third color.
# Test the worst-case number of same-colored neighbors from Y against
# the two possible alternatives for a third-color player in X.
for r, g, h in partitions(400):
    assert min(r, g) <= 200 < 400
    assert min(55 + r, 55 + g) <= 255 < 290 + h
print("Anchor inequalities passed for all 80,601 color counts of a part.")

# Local necessary conditions for a split A and C. Ignore best replies
# of B, D and E. No identities within A or C are used here.
tested = 0
for a, c, (br, bg, _), (dr, dg, _), e in product(
        range(10, 20), range(1, 20), partitions(6), partitions(4), range(6)):
    # a, c and e count the red vertices of A, C and E.
    old_a = c + br + dr + e
    green_a = 20 - c + bg + dg + 5 - e
    if old_a != green_a:  # Nash equilibrium of a split A requires equality
        continue
    # Red and green C players see one E neighbor each. Permit either
    # color present in E, even if the chosen pair is not realizable.
    available = [color for color, size in enumerate((e, 5 - e)) if size]
    for er, eg in product(available, repeat=2):
        red, green = a + br, 20 - a + bg
        if red + (er == 0) > green + (er == 1):
            continue
        if green + (eg == 1) > red + (eg == 0):
            continue
        tested += 1
        assert green_a - 1 < old_a
        assert red - 3 + (eg == 0) < green + (eg == 1)
assert tested > 0
print(f"Four-player move passed in all {tested:,} relaxed split cases.")

# Check strict forced choices without assuming homogeneous B or D.
for (br, bg, bb), (dr, dg, db) in product(partitions(6), partitions(4)):
    assert 4 + bg + dg < min(20 + br + dr, 50 + bb + db)
for br, bg, bb in partitions(3):
    assert 1 + bb < min(20 + br, 5 + bg)
assert 20 < min(25, 19 + 2)


def payoffs(colors):
    return [sum(colors[p] != colors[q] for q in N[p]) for p in V]


for r, g, b in permutations(range(3)):
    for x, y in permutations((r, g)):
        initial = [(r, r, g, b, g, x, y, b)[grp] for grp, i in labels]
        final = [(g, b, r, r, g, x, y, b)[grp] for grp, i in labels]
        before, after = payoffs(initial), payoffs(final)
        assert [p for p in V if initial[p] != final[p]] == list(range(50))
        assert sum(before) == 2 * (483270 - 144)
        assert sum(after) == 2 * (483270 - 214)
        for p in V:
            # The forced profile also passes all unilateral comparisons.
            freq = Counter(initial[q] for q in N[p])
            assert freq[initial[p]] == min(freq[t] for t in range(3))
            if p < 50:
                assert after[p] == before[p] + 1
print("All 12 forced profiles pass Nash tests. All 50 movers gain one in each.")
