"""Independent finite cross-check of the ECT proposal. Uses only Python 3."""
from fractions import Fraction as F


def options(m, jobs, requirement):
    # Every feasible start can be advanced to 0 or a completion of an older
    # job. Between successive completions the residual capacity cannot grow.
    # Using only counts of free processors allows every choice of identities.
    starts = {0} | {end for _, end, _ in jobs}
    for width in range(1, m + 1):
        duration = F(requirement, width) + width - 1
        for start in sorted(starts):
            finish = start + duration
            # Older jobs are disjoint in time on the tested prefixes.
            if all(start >= right or finish <= left or width + used <= m
                   for left, right, used in jobs):
                yield finish, start, width


def check(n):
    m = 25 * n
    widths = (21 * n, 17 * n, m)
    jobs, now = [], 0
    for _ in range(2):
        for w in widths:
            choices = list(options(m, jobs, w * w))
            best = min(f for f, _, _ in choices)
            assert [(s, k) for f, s, k in choices if f == best] == [(now, w)]
            jobs.append((now, best, w))
            now = best
        for w in widths:
            assert min(s for _, s, _ in options(m, jobs, w * w)) == now
    assert now == 2 * (126 * n - 3)
    offline = sum(w * w for w in widths)
    ratio = now * m / (2 * offline)
    assert ratio == F(3150 * n - 75, 1355 * n)
    assert (ratio > F(30, 13)) == (n >= 4)
    assert (ratio > F(58, 25)) == (n >= 12)
    if n == 3:
        assert ratio - F(30 * m - 36, 13 * m - 15) == F(1, 43360)


if __name__ == '__main__':
    for n in [*range(1, 16), 25, 35, 50]:
        check(n)
    print("18 scales passed. Two triples, all widths, all earliest-start candidates.")
