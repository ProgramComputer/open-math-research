"""Blind check for the nine-letter maintenance schedule. Python 3.9+."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import floor, lcm

if not __debug__:
    raise RuntimeError('Run with assertions enabled')

# Rows give the payoffs and probability of a good state at the next epoch,
# from Example 7 of TI 2010-036/4. Order is bad, good.
word = 'WWRWRWRWR'
n = len(word)
states = (0, 1)
model = {'W': ((0, Q(0)), (1, Q(4, 5))), 'R': ((0, Q(3, 10)), (0, Q(1)))}
D = 269919150


def interpolate(ends, x):
    return (1 - x) * ends[0] + x * ends[1]


# Solve the two-state phase chain Poisson equations by row reduction.
# h_i(s) + g - sum_j p_i(s,j) h_(i+1)(j) = r_i(s), normalized by h_0(0)=0.
dim = 2*n + 1
rows = []
for i, a in enumerate(word):
    for s in states:
        r, p = model[a][s]
        row = [Q(0)] * (dim + 1)
        row[2*i + s] = row[-2] = Q(1)
        row[-1] = Q(r)
        row[2*((i + 1) % n)] -= 1 - p
        row[2*((i + 1) % n) + 1] -= p
        rows.append(row)
rows.append([Q(1)] + [Q(0)] * dim)
for j in range(dim):
    k = next(t for t in range(j, dim) if rows[t][j])
    rows[j], rows[k] = rows[k], rows[j]
    rows[j] = [x / rows[j][j] for x in rows[j]]
    for t in range(dim):
        if t != j:
            rows[t] = [a - rows[t][j]*b for a, b in zip(rows[t], rows[j])]

solution = [row[-1] for row in rows]
g = solution[-1]
print('gain', g, 'scaled', D*g, 'LCM of cycle denominators',
      lcm(*(x.denominator for x in solution)))
assert g == Q(1854185, 5398383) and D*g == 92709250
assert g > Q(15, 44) and 0 < 15-g and (15-g)**2 < 216
h = {str(i): tuple(solution[2*i:2*i+2]) for i in range(n)}
assert h['0'][0] == 0


# Direct independent check of fixed point and reported phase range.
def play(x):
    path = [x]
    total = Q(0)
    for a in word:
        reward, prob = zip(*model[a])
        total += interpolate(reward, x)
        x = interpolate(prob, x)
        path.append(x)
    return path, total


lo, hi = (play(Q(s))[0][-1] for s in states)
star = lo / (1-hi+lo)
path, earned = play(star)
print('fixed point', star, 'phase range', min(path), max(path))
assert star == Q(2401425, 3598922) == path[-1]
assert min(path) >= Q(2, 5) and max(path) <= Q(7, 10)
assert earned == n*g and earned < 5

# Construct the two extra lines in the original reward units.
for key, parent, crossing, slope in [('L', '2', Q(2, 5), Q(1)),
                                      ('U', '0', Q(7, 10), Q(17, 5))]:
    v = interpolate(h[parent], crossing)
    h[key] = tuple(v + slope*(s - crossing) for s in states)

reported = [(773253750, 0), (629168250, 92709250), (449061375, 185418500),
            (641516250, 85672875), (464496375, 178382125), (663566250, 72021500),
            (492058875, 164730750), (702941250, 46557625), (541277625, 139266875),
            (269919150, 257075390), (917725110, -101129952)]
assert [(D*(y-x), D*x) for x, y in h.values()] == reported
assert all(-1 <= v <= 4 for line in h.values() for v in line)


def act(a, j):
    return tuple(r - g + interpolate(h[j], p) for r, p in model[a])


cycle = {(a, str((i+1) % n)): str(i) for i, a in enumerate(word)}
assert len(cycle) == n and all(act(a, j) == h[i] for (a, j), i in cycle.items())
assert act('R', '2')[0] > max(h[str(i)][0] for i in range(n)) == h['2'][0]
assert act('W', '0')[1] > max(h[str(i)][1] for i in range(n)) == h['0'][1]


def corners(keys):
    xs = {Q(0), Q(1)}
    for i, j in combinations(keys, 2):
        u, v = [h[i][s]-h[j][s] for s in states]
        if u != v and 0 <= u / (u - v) <= 1:
            xs.add(u / (u-v))
    return xs


def minimum(keys, xs, target):
    return min((max(interpolate(h[i], x) for i in keys) -
                interpolate(target, x), x) for x in xs)


# For each of the 13 remaining pairs take the full envelope at every
# pairwise intersection and both endpoints. Compare the smaller subenvelopes
# in the submitted table separately.
grid = corners(h)
remaining = set(product(model, h)) - set(cycle)
gaps = {key: minimum(h, grid, act(*key)) for key in remaining}
best = min((v, k, x) for k, (v, x) in gaps.items())
print('tested points', len(grid), 'other pairs', len(gaps),
      'minimum gap', best[0], 'at', best[1], 'x =', best[2])
assert len(gaps) == 13 and best == (Q(121495, D), ('W', '3'), Q(7, 10))

table = [('RL', 'L', None, 11733505), ('WU', 'U', None, 6335122),
         ('WL', '46', Q(109211, 220500), 3437577),
         ('RU', '35', Q(109211, 176400), 3642714)]
table += [('R' + j, 'L2', Q(2, 5), gap)
          for j, gap in zip('24681', [11878202, 9962277, 7627402, 4544402, 125465])]
table += [('W' + j, '0U', Q(7, 10), gap)
          for j, gap in zip('3570', [121495, 1424870, 4838745, 12021370])]
assert {tuple(k) for k, *_ in table} == remaining
for k, keys, crossing, claimed in table:
    grid2 = corners(keys)
    assert grid2 - {0, 1} == ({crossing} if crossing else set())
    val, x = minimum(keys, grid2, act(*k))
    assert floor(D*val) == claimed and val <= gaps[tuple(k)][0]
print('The 11 lines and all listed crossings and floors agree.')
w2 = 2*word
assert len({w2[i:i+n] for i in range(n)}) == 9
