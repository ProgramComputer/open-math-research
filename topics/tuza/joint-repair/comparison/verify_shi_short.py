"""Check local replacements and numerical identities in the short Shi audit.
This verifies finite calculations, not applicability to an arbitrary graph.
"""
from fractions import Fraction as Q
from itertools import combinations, product


if not __debug__:
    raise SystemExit('Enable assertions to run this check.')


def edge(letters):
    e = frozenset(letters)
    assert len(e) == 2
    return e


def support(group):
    assert len(group) == len(set(group))
    if len(group) == 3:
        return {edge(ab) for ab in combinations(group, 2)}
    assert len(group) == 4
    # First two letters are the base, except a block with all six edges.
    edges = {edge(ab) for ab in combinations(group, 2)}
    return edges - {edge(group[2:])}


def family(groups):
    total, union = 0, set()
    for group in groups.split():
        block = group.startswith('*')
        group = group.lstrip('*')
        used = support(group)
        if block:
            assert len(group) == 4
            used.add(edge(group[2:]))
        assert not union.intersection(used)
        union.update(used)
        total += len(group)
    return total, union


def verify_rows():
    # Shi, Tuza_Exchanges.tex, lines 161-206. The red edges in a
    # transversal can be made available in their distinct blocks.
    cases = [
        (163, 'urax usby abxy', 'rs', 'urs rax sby uay ubx'),
        (169, 'urxz *xzyw uyv', 'vr', 'uvr uyx rxz yzw'),
        (169, 'urxz *xzyw uyv', 'yr', 'uyv urx yrz xwyz'),
        (193, 'urax usby abxy uvw', 'vr ws', 'uvr uws rax sby uay ubx'),
        (201, 'urax vsay abxy uvw', 'wr ws', 'uva uwr vws ays axbr'),
        (202, 'urax vsay abxy uvw', 'vr ws', 'urx vws abx ays vaur'),
    ]
    total = 0
    for line, old, reds, new in cases:
        for letter in ('w', 'b') if line >= 201 else ('w',):
            before, available = family(old.replace('w',letter))
            red = {edge(pair) for pair in reds.replace('w',letter).split()}
            assert red.isdisjoint(available)
            after, required = family(new.replace('w',letter))
            assert required <= available | red
            assert before < after
            total += 1
    print(total, "local exchanges have disjoint supports, available edges and strict gain.")


def verify_other_scores():
    for k in range(4):
        for b in range(k+1):
            for j in range(min(k-b,b)+1):
                before = 12+k
                planned = 9+(3-k)+3*(k-b)+4*b
                assert planned-b-j >= before+(k>0)
            if k==3 and b>=2:
                assert k+b-4-(b-2)>0
    for repeated in (0,1):
        base = 9+repeated
        assert 9+repeated+1 > base
        assert 9+repeated+3 > base+1
        assert 9+4-1 > base+1
    print("Partner and target score bounds passed.")


def verify_counts():
    bits = tuple(product((0,1),repeat=4))
    balanced = [s for s in bits if sum(s)==2]
    assert len(balanced)==6
    same = sum(sum(s[i]==s[j] for i,j in combinations(range(4),2)) for s in bits)
    assert Q(same,len(bits))==3
    assert (Q(same,len(bits))+2)/2 == Q(5,2)
    large = sum(s.count(s[0])>=3 for s in bits)
    assert Q(large,len(bits))==Q(1,2)
    assert all((3-size)+(size-1)==2 for size in (1,2,3))
    # Verify the cost identity on each coordinate of (p,a,D,d,t).
    for j in range(5):
        p,a,D,d,t = [int(i==j) for i in range(5)]
        n=p+d
        cut=5*p+a-D-2*t
        core=3*p-2*a+D+9*d-t
        assert 2*cut+core==13*n-D-4*d-5*t
    print("Block probabilities and 5t <= 13n-D-4d identity passed.")


if __name__ == '__main__':
    verify_rows()
    verify_other_scores()
    verify_counts()
