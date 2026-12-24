"""Independent check by adjoining owners up to relabeling, Python 3.10+."""
from collections import Counter
from itertools import combinations, permutations, product, groupby
from math import factorial
from pathlib import Path


def canonical(masks, r):
    # Sort owners by the three multiplicities at their vertices and allow all ties.
    signatures = [tuple(sorted(m.bit_count() for m in masks if m >> i & 1))
                  for i in range(r)]
    assert all(len(s) == 3 for s in signatures)
    key = signatures.__getitem__
    order = sorted(range(r), key=key)
    options = [list(permutations(group)) for _, group in groupby(order, key)]
    members = [[i for i in range(r) if m >> i & 1] for m in masks]
    best = None
    for parts in product(*options):
        image = [0] * r
        for j, i in enumerate(sum(parts, ())):
            image[i] = 1 << j
        new = tuple(sorted(sum(image[i] for i in block) for block in members))
        if best is None or new < best:
            best, aut = new, 1
        elif new == best:
            aut += 1
    assert factorial(r) % aut == 0
    return best, factorial(r) // aut


def systems():
    reps = {(): 1}
    for i in range(7):
        bit = 1 << i
        next_reps = {}
        extensions = set()
        for m in reps:
            for k in range(4):
                for C in combinations(range(len(m)), k):
                    if any(m[x] & m[y] for x, y in combinations(C, 2)):
                        continue
                    out = [m[x] + bit if x in C else m[x] for x in range(len(m))]
                    extensions.add(tuple(sorted(out + [bit] * (3 - k))))
        for raw in extensions:
            rep, weight = canonical(raw, i+1)
            next_reps[rep] = weight
        reps = next_reps
        print(i+1, 'owners', len(reps), 'orbits', sum(reps.values()), 'systems')
    return reps


def alternative(triples, used=0, start=0):
    # The new triangles in a second decomposition fill whole old owners.
    if used and all((used >> i & 7) in (0, 7) for i in range(0, 21, 3)):
        return True
    return any(not used & triples[i] and alternative(triples, used | triples[i], i+1)
               for i in range(start, len(triples)))


def classify(m, witnesses=None):
    # Each demand is identified by the three owners meeting pairwise
    # at distinct vertices. Their three common vertices yield the edges.
    O = [{v for v, mask in enumerate(m) if mask >> i & 1} for i in range(7)]
    E = {e: 3*i+j for i, o in enumerate(O) for j, e in enumerate(combinations(sorted(o), 2))}
    assert len(E) == 21
    D = []
    for A, B, C in combinations(O, 3):
        V = (A & B) | (A & C) | (B & C)
        if len(V) == 3:
            D.append(tuple(E[e] for e in combinations(sorted(V), 2)))
    # Generate all unions of three purchases. Include smaller purchases via 0.
    full = (1 << len(D)) - 1
    hit = [sum(1 << j for j, d in enumerate(D) if i in d) for i in range(21)]
    one = set(hit) | {0}
    two = {a | b for a in one for b in one}
    three = {a | b for a in two for b in one}
    if full in three:
        return 0, {}
    if alternative([sum(1 << e for e in d) for d in D]):
        return 1, {}
    # Check every prescription against all three-edge covers, caching equal unions.
    possible = {}
    exceptional = set()
    for p in product(*(range(i, i+3) for i in range(0, 21, 3))):
        bought = 0
        for e in p:
            bought |= hit[e]
        if bought not in possible:
            possible[bought] = any(bought | x == full for x in three)
            if not possible[bought]:
                assert any(bought | x | y == full for x in two for y in two)
        if not possible[bought]:
            exceptional.add(p)
    thresholds = Counter()
    for p in sorted(exceptional):
        good = {e for e in range(21)
                if p[:e//3] + (e,) + p[e//3+1:] not in exceptional}
        # A fixed owner must block each co-occurring pair of good edges to
        # defeat the conclusion that one unblocked good position is marked.
        links = {(1 << (e//3)) | (1 << (f//3))
                 for d in D for e, f in combinations(good.intersection(d), 2)}
        blockers = [S for S in range(128) if all(S & L for L in links)]
        thresholds[min(S.bit_count() for S in blockers)] += 1
        if witnesses is not None:
            positions = list(E)
            for S in blockers:
                if S.bit_count() <= 3:
                    edges = ' '.join(''.join(map(str, positions[e])) for e in p)
                    fixed = tuple(i for i in range(7) if S >> i & 1)
                    witnesses.append((edges, fixed))
    return 2 + bool(exceptional), thresholds


if __name__ == '__main__':
    counts, hist, exceptions = Counter(), Counter(), {}
    for m, size in systems().items():
        kind, thresholds = classify(m)
        counts[kind] += size
        if thresholds:
            exceptions[m] = thresholds
            hist.update(thresholds)
    print('Counts by first successful test or exception', sorted(counts.items()))
    print('Exceptional orbits', len(exceptions), 'bad prescriptions on representatives', sum(hist.values()))
    print('Minimum blocking sizes', sorted(hist.items()))
    assert min(hist) >= 3
    folder = Path(__file__).resolve().parent.parent
    rows = (folder / 'reps.txt').read_text().splitlines()
    logs = (folder / 'screen.log').read_text().splitlines()
    assert len(rows) == len(logs) == len(exceptions)
    for j, (row, log) in enumerate(zip(rows, logs)):
        rep, _ = canonical(tuple(map(int, row.split())), 7)
        H = exceptions.pop(rep)
        assert list(map(int, log.split()[:4])) == [j, 4, sum(H.values()), min(H)]
    assert not exceptions
    # Row 22 is the sole orbit with threshold 3. Recover every blocker there.
    assert [i for i, row in enumerate(logs) if int(row.split()[3]) == 3] == [22]
    witnesses = []
    classify(tuple(map(int, rows[22].split())), witnesses)
    assert witnesses == [('36 04 12 13 25 58 68', (0, 4, 5)),
                         ('36 47 12 13 25 58 68', (0, 3, 4))]
    for p, fixed in witnesses:
        print('Row 22 prescription', p, 'blocked by', fixed)
    print('PASS')
