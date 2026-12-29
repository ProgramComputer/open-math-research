"""Reconstruct the k=7 instance from the jobs. Run with python3 verify.py."""
from fractions import Fraction
from collections import Counter

K, CAP = 7, 7001
SCALES = [6, 6, 1, 1, 1, 1]
# Jobs have fields family, local number, volume, weight.
jobs = [(family, j, v, c * scale)
        for family, scale in enumerate(SCALES)
        for j, (v, c) in enumerate([(1000, 1001)] * 6 + [(2, 2), (1000, 999)])]
assert len(jobs) == 48 and all(0 < K * v < CAP and c > 0 for _, _, v, c in jobs)


def volume(batch):
    return sum(j[2] for j in batch)


def weight(batch):
    return sum(j[3] for j in batch)


def cost(schedule):
    assert Counter(job for b in schedule for job in b) == Counter(jobs)
    assert all(len({j[0] for j in b}) == 1 and volume(b) <= CAP for b in schedule)
    # Every batch takes one unit of time.
    return sum(i * weight(b) for i, b in enumerate(schedule, 1))


greedy, alternative = [], []
for family in range(len(SCALES)):
    member = [j for j in jobs if j[0] == family]
    local = []
    for job in sorted(member, key=lambda j: Fraction(j[3], j[2]), reverse=True):
        for batch in local:
            if volume(batch) + job[2] <= CAP:
                batch.append(job)
                break
        else:
            local.append([job])
    greedy.extend(local)
    alternative.extend([[j for j in member if j[2] == v] for v in [1000, 2]])
for plan in [greedy, alternative]:
    plan.sort(key=weight, reverse=True)
    print([weight(b) for b in plan], cost(plan))
g, c = cost(greedy), cost(alternative)
assert g == 348156 and c == 252444
assert (K + 1) * g - (K + 4) * c == 8364
print(f"Certified lower bound {Fraction(g,c)} > {Fraction(K+4,K+1)}")
