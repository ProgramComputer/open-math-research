"""Stress test the six-demand argument (lines 387-436).

This is a relaxation of the local no-chord consistency conditions.
Use only when accompanied by the mapping argument in the review.
"""
from functools import lru_cache
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O")


# b basic, f fixed fan basic, R reserve strong (inputless), m marked
# reserve, B base and z additional reserve in the shared medium case.
# In the exceptional medium case its short basic tip occurs on the
# long demand, which admits at least two marked reserves.
TYPES = {
    "fan": ("f", "bbb"),
    "reserve": ("RR", "bbb"),
    "short": ("bm", "bb"),
    "long": ("bb", "bbb"),
    "ordinary": ("bbB", "bb"),
    "medium": ("bBB", "bbb"),
    "distinct": ("bBBB", "bb"),
    "shared": ("bBBB", "bbzz"),
}


def cases():
    # Orientations matter. Rotation by whole pairs and reversal suffice.
    variants = [a for t in TYPES.values() for a in (t, t[::-1])]
    for x in product(variants, repeat=3):
        def cyclic_min(y):
            return min(y[i:]+y[:i] for i in range(3))
        rev = tuple(a[::-1] for a in x[::-1])
        if min(cyclic_min(x), cyclic_min(rev)) == x:
            yield x


def test(shape):
    slots = sum(shape, ())
    choices = [list(enumerate(x)) for x in slots]
    guards = {}
    exclusive = []
    def literal(i, p, j, q, mark_input):
        # A forbidden choice pair. Local failures on neighboring slots
        # form a partial matching. Nonlocal input collisions are limited
        # to one base per mark per base slot.
        key = (i,p,j,q,mark_input)
        if key not in guards:
            guards[key] = len(guards)
            if mark_input:
                row = (i,j,q) if slots[i][p] == 'B' else (j,i,p)
                exclusive.append({('input',row)})
            else:
                exclusive.append({('local',i,p,j), ('local',j,q,i)})
        return 1 << guards[key]

    clauses = set()
    for vector in product(*choices):
        options = ''.join(t for _,t in vector)
        if options.count("B") > 1:
            continue
        if 'z' in options and sum(t in 'mRz' for t in options) > 1:
            continue
        if any(options[i]+options[(i+1)%6] in ('zB','Bz') for i in range(6)):
            continue
        clause = 0
        for i, (p, x) in enumerate(vector):
            j = (i+1)%6
            q, y = vector[j]
            if (x=='f' and y in 'fmRz') or (y=='f' and x in 'mRz'):
                continue
            if i%2==0 and (x in 'mRz' or y in 'mRz'):
                if 'B' not in (x,y):
                    continue
            if i%2==0 and 'bBBB' in shape[i//2] and x==y=='b':
                pair=shape[i//2]
                if 'bb' in pair:
                    continue
                # The shared tip is listed first in the long demand.
                if p==q==0:
                    clause = None
                    break
                continue
            clause |= literal(i,p,j,q,False)
        if clause is None:
            continue
        if 'B' in options:
            i = options.index('B')
            for j,(q,y) in enumerate(vector):
                if y in 'mz' and i//2 != j//2:
                    clause |= literal(i,vector[i][0],j,q,True)
        clauses.add(clause)
    if 0 in clauses:
        return True
    # A simultaneous obstruction must hit every clause and use at most
    # one literal per exclusion class. A bit denotes a whole literal.
    forbidden = [
        sum(1<<j for j,b in enumerate(exclusive) if a&b)
        for a in exclusive
    ]
    @lru_cache(None)
    def avoid(cnf):
        if not cnf:
            return ()
        if 0 in cnf:
            return None
        row = min(cnf, key=lambda c:(c.bit_count(), c))
        while row:
            bit = row & -row
            row -= bit
            idx = bit.bit_length()-1
            leftover = frozenset(c&~forbidden[idx] for c in cnf if not c&bit)
            resp = avoid(leftover)
            if resp is not None:
                return (idx,)+resp
        return None
    failure = avoid(frozenset(clauses))
    avoid.cache_clear()
    if failure is not None:
        print(shape, [k for k,v in guards.items() if v in failure])
    return failure is None


if __name__ == "__main__":
    count = bad = 0
    for case in cases():
        count += 1
        if not test(case):
            bad += 1
    print("Cases", count, "with possible obstruction", bad)
    assert count == 688 and bad == 0
