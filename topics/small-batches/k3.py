"""Reconstruct the k=3 instance from the jobs. Run with python3 k3.py."""
from fractions import Fraction
from collections import Counter

K, CAP = 3, 3001
SCALES = [16, 8, 8, 4, 4, 4, 2, 2, 2, 1]
# Jobs have fields family, local number, volume, weight.
jobs = [(family, j, v, c * scale)
        for family, scale in enumerate(SCALES)
        for j, (v, c) in enumerate([(1000, 1001)] * 2 + [(2, 2), (1000, 999)])]
assert len(jobs) == 40 and all(0 < K * v < CAP and c > 0 for _, _, v, c in jobs)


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
print(g*4-7*c)
assert (g,c,4*g-7*c)==(916344,523542,582)
