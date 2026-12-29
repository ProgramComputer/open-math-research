"""Reconstruct the six-party impossibility witness with integer arithmetic.

Python 3.9 or later, standard library only. Run python3 check.py.
"""
from itertools import product

v = (567, 495, 63, 7, 1, 1)
D = sum(v)
H = 567
N = range(6)


def quota(votes, h):
    return [divmod(w*h, D) for w in votes]


def feasible(votes, h):
    options = [(q, q+1) if r else (q,) for q, r in quota(votes, h)]
    return [x for x in product(*options) if sum(x)==h]


def bound(votes, j, t):
    # If the top j parties exceed their joint quota Q by a seat at H,
    # they must have exceeded the sum of their lower quotas at H-t.
    assert sum(votes)==D and min(votes)>0
    Q, r = divmod(sum(votes[:j])*H, D)
    assert r==0
    b, residues = zip(*quota(votes, H-t)[:j])
    assert sum(b)==Q-t
    assert all(sum(x[:j])>=Q-t for x in feasible(votes, H-t))
    assert sum(residues)==t*sum(votes[j:])
    print(votes, j, Q, H-t, b, residues, sum(residues))
    return Q, sum(residues)


base = feasible(v, H)
lower, p = zip(*quota(v, H))
assert len(base)==20 and all(2*z==D for z in p)
Q2, e2 = bound(v, 2, 1)
Q4, e4 = bound(v, 4, 63)
assert all(sum(x[:2])-Q2 in (-1, 0, 1) for x in base)
# Mean Q2 implies equal probabilities of deficits and excesses by one.
errors = [e2, e4]
covered = {x for x in base if sum(x[:2])<Q2 or sum(x[:4])>Q4}
for donor,recipient in product((0,1),(4,5)):
    T = (1-donor, 2, recipient)
    w = tuple(z+(i==recipient)-(i==donor) for i,z in enumerate(v))
    assert all(w[i]>=v[i] if i in T else w[i]<=v[i] for i in N)
    Q3, e3 = bound(w, 3, 8+donor)
    errors.append(e3)
    k = sum(lower[i]+1 for i in T)
    covered.update(x for x in base if sum(x[i] for i in T)>=k)
    for y in feasible(w, H):
        if sum(y[i] for i in T)>=k:
            assert sum(y[:3])>Q3
    print('coalition',tuple(i+1 for i in T), 'threshold',k)
assert all(x in covered for x in base if x[2]>lower[2])
assert errors == [72,126,80,80,90,90]
assert p[2] > sum(errors)
print(f'Contradiction: {p[2]}/{D} <= {sum(errors)}/{D}.')
