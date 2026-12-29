"""Rational verification of the two-state work/repair certificate.

Run with python3 check.py and assertions enabled. No third-party packages.
"""
from fractions import Fraction as Q

PERIOD = 'WWRWRWRWR'
SCALE = 269919150
GAIN = 92709250
MARGIN = 121495
LINES = {
    0: (773253750, 0),
    1: (629168250, 92709250),
    2: (449061375, 185418500),
    3: (641516250, 85672875),
    4: (464496375, 178382125),
    5: (663566250, 72021500),
    6: (492058875, 164730750),
    7: (702941250, 46557625),
    8: (541277625, 139266875),
    'L': (269919150, 257075390),
    'U': (917725110, -101129952),
}
AUXILIARY = {
    ('R', 'L'): ('L',),
    ('W', 'U'): ('U',),
    ('W', 'L'): (4, 6),
    ('R', 'U'): (3, 5),
    **{('R', j): ('L', 2) for j in (2, 4, 6, 8, 1)},
    **{('W', j): (0, 'U') for j in (3, 5, 7, 0)},
}


def line(i, x):
    m, b = LINES[i]
    return m*x+b


def step(action, x):
    # Rows and columns are bad, good. Reward precedes the transition.
    if action == 'W':
        matrix = ((Q(1), Q(0)), (Q(1, 5), Q(4, 5)))
        reward = (0, 1)
    else:
        assert action == 'R'
        matrix = ((Q(7, 10), Q(3, 10)), (Q(0), Q(1)))
        reward = (0, 0)
    assert all(sum(row) == 1 for row in matrix)
    return ((1-x)*matrix[0][1] + x*matrix[1][1],
            (1-x)*reward[0] + x*reward[1])


def transform(action, i, x):
    y, r = step(action, x)
    return SCALE*r-GAIN+line(i, y)


def verify():
    assert __debug__, 'Run without -O to enable checks'
    assert Q(GAIN, SCALE) == Q(1854185, 5398383)
    all_cases = {(a, j) for a in 'WR' for j in LINES}
    for j in LINES:
        assert all(-SCALE <= line(j, x) <= 4*SCALE for x in (0, 1))
    for i, action in enumerate(PERIOD):
        j = (i+1) % len(PERIOD)
        for x in (0, 1):
            assert transform(action, j, x) == line(i, x)
        all_cases.remove((action, j))
    assert all_cases == set(AUXILIARY)
    slacks = []
    for (action, j), pair in AUXILIARY.items():
        knots = [Q(0), Q(1)]
        if len(pair) == 2:
            (m, b), (n, d) = (LINES[i] for i in pair)
            assert m < n
            cross = Q(b-d, n-m)
            assert 0 < cross < 1
            knots.append(cross)
        def gap(x):
            return max(line(i, x) for i in pair) - transform(action, j, x)
        slack = min(gap(x) for x in knots)
        assert slack >= MARGIN
        slacks.append(slack)
        print(action, j, pair, 'crossing', knots[2] if len(knots)>2 else '-',
              'minimum scaled gap', slack, 'floor', slack.numerator//slack.denominator)
    assert min(slacks) == MARGIN
    # Direct stationary orbit check from the two transition matrices.
    x = Q(2401425, 3598922)
    total = Q(0)
    for action in PERIOD:
        x, r = step(action, x)
        total += r
    assert x == Q(2401425, 3598922) and total/9 == Q(GAIN, SCALE)
    print('Checked 9 identities and 13 strict bounds.')
    print('Average reward', total/9, 'minimum unscaled gap', Q(MARGIN, SCALE))


if __name__ == '__main__':
    verify()
