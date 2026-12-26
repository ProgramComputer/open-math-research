"""Local tests for the donor exchange. No global budget computation."""
from itertools import combinations, product
from functools import cache
from collections import Counter
from fractions import Fraction as Q
from math import prod


def bits(n):
    return product(range(2), repeat=n)


def test_donor():
    # Keys of an owner position are its two vertex names. The matching spoke
    # uses its third vertex and its tip. Test the four-clique pages directly.
    def check_pages(owner, tip, bought, spokes):
        hit = {frozenset(pair) for pair in bought}
        hit.update(frozenset(set(owner).difference(pair) | {tip}) for pair in spokes)
        for tri in combinations(owner + tip, 3):
            assert any(edge <= set(tri) for edge in hit)

    checks = 0
    for qy, qw in product(["ax", "bx"], ["ag", "zg"]):
        uniform = [("abx", "t", "ab", qy, "bx" if qy == "ax" else "ax"),
                   ("azg", "k", "az", qw, "zg" if qw == "ag" else "ag")]
        tally = Counter()
        tests = Counter()
        for values in bits(6):
            color = dict(zip("abdzxg", values))
            def same(edge):
                return color[edge[0]] == color[edge[1]]
            # 0, 1, 2 means H, Q, P split. Use 3 for monochromatic.
            types = []
            for owner, tip, *edges in uniform:
                uncut = [j for j, pos in enumerate(edges) if same(pos)]
                types.append(uncut[0] if len(uncut) == 1 else 3)

            donor = ["bd", "zd", "bz"]
            purchased = {pos for pos in donor if same(pos)}
            original = set() if len(purchased) == 3 else purchased.intersection(donor[:2])
            separate = purchased == {"bz"}
            late = set()
            extra = False
            if separate and all(not same(row[2]) for row in uniform):
                gifts = {pos for pos, role in zip(donor[:2], types) if role == 1}
                if gifts:
                    separate = False
                    purchased |= gifts
                    if len(gifts) == 1:
                        late = gifts
                    else:
                        extra = True
            check_pages("bdz", "v", purchased, original | late | ({"bz"} if separate else set()))
            assert len(purchased) + separate == sum(same(pos) for pos in donor) + (same("bz") and not same("bd")) + extra
            for face in "bz":
                for event in (late | ({"both"} if extra else set())):
                    tally[face, color[face], event] += 1
            permitted = []
            for index, (owner, tip, H, Q2, P) in enumerate(uniform):
                role = types[index]
                uncut = same(donor[index])
                can_q = uncut or (same("bz") and not same("bd"))
                can_p = uncut
                tests[index, role, "M"] += can_q
                tests[index, role, "K"] += can_p
                # Fixed with virtual roles, nonfixed retained, and both
                # admissible omission types. Other tests can veto omissions.
                opts = [(True, False), (False, False)]
                if (role == 1 and can_q) or (role == 2 and can_p):
                    opts.append((False, True))
                permitted.append(opts)
            for state in product(*permitted):
                for index, ((fixed, omit), (owner, tip, H, Q2, P)) in enumerate(zip(state, uniform)):
                    paid = {pos for pos in (H, Q2, P) if same(pos)}
                    if not omit:
                        paid.add(H)
                    role = types[index]
                    requested = ({H} if fixed or role == 0 or (role == 2 and not omit) else
                                 {Q2} if role == 1 else {P} if role == 2 else set())
                    assert H in paid or donor[index] in purchased
                    check_pages(owner, tip, paid, requested)
                checks += 1
        for face, face_bit, event in product("bz", range(2), ("bd", "zd", "both")):
            assert tally[face, face_bit, event] == 1  # one out of 32
        for index, role in product(range(2), range(4)):
            assert tests[index, role, "M"] == 12
            assert tests[index, role, "K"] == 8
    print("Donor and neighbor purchase cases", checks)


def test_face():
    # Packed slots opposite to three labels. Bit masks let us check the
    # proposed budgets by optimizing over all covers meeting the constraints.
    vertices = set(range(4))
    slot_edges = [set(edge) for edge in combinations(range(3), 2)]
    edges = slot_edges + [vertices - edge for edge in slot_edges]
    pages = [sum(1 << i for i, edge in enumerate(edges) if edge <= set(tri))
             for tri in combinations(range(4), 3)]
    covers = [m for m in range(64) if all(m & page for page in pages)]
    @cache
    def minimum(J, needed, selected):
        must = needed | selected | (selected << 3)
        return min((m & ~(J << 3)).bit_count() for m in covers if (m & must) == must)
    def charge(active):
        a = active.bit_count()
        return int(a >= 2) if not J else a - 1 - int(bool(active & J))
    def slots(subset):
        return [1 << i for i in range(3) if subset & (1 << i)]
    def mask(kinds):
        return sum((v in kinds) << i for i, v in enumerate(pattern))
    count = 0
    # 0 empty, 1 stable, 2 lone P surviving, 3 lone P canceled,
    # 4 several nonstable surviving in part or whole, 5 several all canceled.
    for pattern in product(range(6), repeat=3):
        initial = mask([1, 2, 3, 4, 5])
        stable = mask([1])
        survived = mask([1, 2, 4])
        isolated = mask([3])
        single_p = mask([2, 3])
        for J in range(8):
            credit = Q(0)
            for i in slots(isolated):
                others = initial ^ i
                if not J:
                    if others.bit_count() == 1:
                        credit += Q(1, 2) if others & single_p else 1
                elif not J & i:
                    credit += 1
                else:
                    credit += Q(int(bool(J & others)) + int(bool(J & stable)), 2)
            assert charge(survived) + credit <= charge(initial)
            choices = (slots(survived) if not J and survived.bit_count() in (1, 2) else [0])
            for late, selected in product(range(8), choices):
                cost = Q(0)
                for i in slots(late & ~stable):
                    cost += 1
                    if not J and not (initial & ~i):
                        cost -= Q(1, 2)
                    elif J & i and not (initial & (J ^ i)):
                        cost -= Q(1, J.bit_count())
                required = survived | late
                if J.bit_count() == 1:
                    required |= J  # includes the forced large-label case
                optimum = minimum(J, required, selected)
                assert optimum <= 2 + charge(survived) + cost
                count += 1
    print("Face cases with selected labels retained", count)


def test_joint():
    # Each primary overlap is one pair of stable events, each competitor
    # overlap one pair of initial events of any of the three indicated kinds.
    # Unit signs at the private vertices are indexed by 0,1 and 2,3.
    def event(kind, color, shared, private):
        return ((shared == private != color) if kind == 0 else
                (shared != color) if kind == 1 else (private != color))
    @cache
    def avoid(x, y, first, second):
        choices = bits(3)
        return sum(not event(first, x, w, a) and not event(second, y, w, b)
                   for w, a, b in choices)
    cases = 0
    faces = list(product(range(2), (2, 3)))
    signs = list(bits(4))
    for m, n in product((1, 2), repeat=2):
        for primary in product(faces, repeat=m):
            # P(at least one stable request at each primary slot | signs)
            # counted by both inactive and the individual inactivity counts.
            joint = []
            for u in signs:
                both = prod(avoid(u[x], u[y], 0, 0) for x, y in primary)
                joint.append(8**m - 2 * 6**m + both)
            for x, y in faces:
                for tests in product(list(product(range(3), repeat=2)), repeat=n):
                    count = sum(number * prod(avoid(u[x], u[y], a, b) for a, b in tests)
                                for number, u in zip(joint, signs))
                    probability = Q(count, 16 * 8**(m+n))
                    bound = (1-Q(3, 4)**m)**2 * prod(
                        Q(1,2) if kind else Q(3,4) for pair in tests for kind in pair)
                    assert probability >= bound
                    cases += 1
    print("Joint stable and inactivity cases", cases)


if __name__ == "__main__":
    assert __debug__
    test_donor()
    test_face()
    test_joint()
