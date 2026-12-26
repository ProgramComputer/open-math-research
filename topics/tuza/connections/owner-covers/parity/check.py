"""Local tests of affine.md. Python 3.10+, standard library, run without -O."""

from functools import reduce
from itertools import combinations, product
from operator import xor

from spine import build


def subsets(seq):
    for size in range(1, len(seq) + 1):
        yield from combinations(seq, size)


def add(items):
    return reduce(xor, items, 0)


def evaluate(form, bits):
    # In symbolic right sides bit zero is the constant.
    return (form & (1 + 2 * bits)).bit_count() & 1


def parity_lemma():
    tests = 0
    for size in range(1, 4):
        for forms in product(range(16), repeat=size):
            covered = all(any(evaluate(q, u) == 0 for q in forms) for u in range(8))
            witness = any(add(s) == (1 + len(s)) % 2 for s in subsets(forms))
            assert covered == witness
            tests += 1
    print("pointwise coverage versus parity identities", tests)


def solve(n, h, rows):
    """Solve Aq=c+BY with n positions and h independent core bits.

    Return the forms and total number of input bits, or None if inconsistent.
    In a row (left, right), left is the mask of adjustable positions.
    """
    pivots = {}
    for left, right in rows:
        assert 0 <= left < 1 << n and 0 <= right < 2 << h
        while left:
            i = left.bit_length() - 1
            if i not in pivots:
                pivots[i] = (left, right)
                break
            other, symbolic = pivots[i]
            left ^= other
            right ^= symbolic
        if not left and right:
            return None
    forms = []
    inputs = h
    for i in range(n):
        if i in pivots:
            left, right = pivots[i]
            forms.append(right ^ add(q for j, q in enumerate(forms) if left >> j & 1))
        else:
            inputs += 1
            forms.append(1 << inputs)
    for left, right in rows:
        assert add(q for j, q in enumerate(forms) if left >> j & 1) == right
    return forms, inputs


def support_test():
    tests = passed = 0
    possible = list(product(range(4), range(8)))
    for count in range(4):
        for rows in combinations(possible, count):
            tests += 1
            table = []
            for core in range(4):
                values = {q for q in range(4)
                          if all((left & q).bit_count() % 2 == evaluate(right, core)
                                 for left, right in rows)}
                table.append(values)
            result = solve(2, 2, rows)
            assert (result is not None) == all(table)
            if result is not None:
                passed += 1
                forms, inputs = result
                for core, expected in enumerate(table):
                    actual = {sum(evaluate(q, u) << i for i, q in enumerate(forms))
                              for u in range(core, 1 << inputs, 4)}
                    assert actual == expected
    print("linear systems", tests, "passing with full support", passed)


def parity_row(subset):
    left = add(e[0] for e in subset)
    right = ((1 + len(subset)) % 2) ^ add(e[1] for e in subset)
    return left, right


def choices(clauses):
    options = [[parity_row(s) for s in subsets(c)] for c in clauses]
    return product(*options)


def cost_test():
    # Two adjustable positions and the three core positions of a triangle.
    # The core forms are Y0+Y1, Y0+Y2, Y1+Y2.
    positions = [(1, 0), (2, 0), (0, 6), (0, 10), (0, 12)]
    clauses = [s for s in subsets(positions) if len(s) <= 3 and any(p[0] for p in s)]
    prescribed = [[(1 << i, c) for i, c in enumerate(fixed) if c is not None]
                  for fixed in product((None, 0, 1), repeat=2)]
    tests = 0
    # With two adjustable positions, the span of the auxiliary coefficient
    # vectors has rank at most two. Two auxiliary bits therefore suffice.
    by_value = [sum(1 << u for u in range(32) if evaluate(f, u)) for f in range(64)]
    for size in range(1, 3):
        for family in combinations(clauses, size):
            tests += 1
            direct, fair = set(), False
            for a, b in product(range(64), repeat=2):
                lookup = {(1, 0): a, (2, 0): b, (0, 6): 6, (0, 10): 10, (0, 12): 12}
                if all(not reduce(int.__and__, (by_value[lookup[t]] for t in clause))
                       for clause in family):
                    direct.add((a, b).count(0) - (a, b).count(1))
                    fair |= 0 not in (a, b)
            costs, individual = set(), False
            for rows in choices(family):
                for extra in prescribed:
                    result = solve(2, 3, [*rows, *extra])
                    if result is not None:
                        forms, _ = result
                        costs.add(forms.count(0) - forms.count(1))
                        individual |= not extra and 0 not in forms
            assert direct == costs and fair == individual
    print("cost balances and marginal tests", tests)


def examples():
    _, _, _, _, legs, demands = build(4)
    masks = {e: (1 << i, 0) for i, e in enumerate(sorted(legs))}
    # A singleton witness on any pair or triple would violate the marginal test.
    pairs = [parity_row([masks[e] for e in d]) for d in demands if len(d) == 2]
    triple, = [[masks[e] for e in d] for d in demands if len(d) == 3]
    pair_forms, _ = solve(14, 0, pairs)
    assert all(q > 1 for q in pair_forms)
    for s in subsets(triple):
        result = solve(14, 0, [*pairs, parity_row(s)])
        assert result is None or 0 in result[0]
    print("spine r=4 pair law fair, triple choices failing marginal test", 7)

    vb, vc, va = (1, 0), (2, 0), (0, 6)
    rows = [parity_row([vb, va]), parity_row([vc, va])]
    forms, inputs = solve(2, 2, rows)
    assert forms == [7, 7] and inputs == 2
    print("mixed example leg forms", forms, "with hinge form", 6)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parity_lemma()
    support_test()
    cost_test()
    examples()
