"""Exact cap-four ladder certificate. Requires Python 3 and python-flint."""
from collections import Counter
from flint import fmpz_poly as Poly

x = Poly([0, 1])
one = Poly([1])


def transitions(top, bottom):
    """Enumerate edge choices and return (destination, closed pieces)."""
    counts = Counter()
    for mask in range(8):
        u, v, rung = mask >> 2, (mask >> 1) & 1, mask & 1
        if bottom == -1:
            closed = int(not (u or v))
            if u and v:
                dest = (top + 2 + rung, -1)
            elif rung:
                dest = (top + 2 if u or v else 1, -1)
            else:
                dest = ((top + 1) * u, (top + 1) * v)
        else:
            closed = int(top > 0 and not u) + int(bottom > 0 and not v)
            a, b = u * (top + 1), v * (bottom + 1)
            dest = (a + b + 1, -1) if rung else (a, b)
        if max(dest) <= 4:
            if dest[1] != -1:
                dest = tuple(sorted(dest, reverse=True))
            counts[dest, closed] += 1
    return counts


def construct_transfer():
    states = [(0, 0), (1, -1)]
    for state in states:
        for dest, _ in transitions(*state):
            if dest not in states:
                states.append(dest)

    rows = []
    for state in states:
        row = {}
        for (dest, closed), multiplicity in transitions(*state).items():
            key = states.index(dest)
            row[key] = row.get(key, Poly()) + multiplicity * (-x)**closed
        rows.append(row)
    closure = [(-x)**(int(a > 0) + int(b > 0)) for a, b in states]
    return rows, closure


def apply(rows, vector):
    return [sum((entry * vector[j] for j, entry in row.items()), Poly())
            for row in rows]


def exact_divide(poly, divisor):
    assert not poly % divisor
    return poly // divisor


def lags_from_traces(traces):
    lags = [-one]
    for i in range(1, len(traces)):
        weighted_trace = sum((p * q for p, q in zip(lags, traces[i:0:-1])), Poly())
        lags.append(exact_divide(-weighted_trace, i))
    return lags[1:]


def traces_from_lags(lags, maximum):
    traces = [len(lags) * one]
    for i in range(1, maximum + 1):
        earlier = sum((p * q for p, q in zip(lags, traces[i - 1:0:-1])), Poly())
        leading = i * lags[i - 1] if i <= len(lags) else Poly()
        traces.append(earlier + leading)
    return traces


def construct_recurrence():
    transfer, closure = construct_transfer()
    size = len(transfer)
    assert size == 19
    traces = [size * one] + [Poly() for _ in range(size)]
    for i in range(size):
        v = [one * int(i == j) for j in range(size)]
        for j in range(1, size + 1):
            v = apply(transfer, v)
            traces[j] += v[i]

    full_lags = lags_from_traces(traces)
    assert not any(full_lags[15:]) and full_lags[14]
    lags = full_lags[:15]

    rows = [one]
    v = closure
    for _ in range(size):
        rows.append(v[0] + v[1])
        v = apply(transfer, v)
    for n in range(15, size + 1):
        assert rows[n] == sum((p * q for p, q in zip(lags, rows[n-1::-1])), Poly())
    for n in range(size + 1, 224):
        rows.append(sum((p * q for p, q in zip(lags, rows[n-1::-1])), Poly()))
    return lags, rows


DENOMINATOR = 4096
SCALE = 16
BASE_INDEX = 8
PATCHES = [
    # Left and right numerators, stride, coefficients for r and s.
    (32, 47, 2, 36443, 0),
    (47, 63, 2, 24202, 0),
    (63, 95, 2, 12543, 0),
    (95, 159, 2, 2056, 0),
    (159, 287, 2, 644, 0),
    (287, 542, 2, 0, 404491),
    (542, 1052, 1, 30, 644),
    (1052, 1562, 2, 0, 546688),
    (1562, 2072, 2, 0, 477049),
    (2072, 3092, 2, 0, 428287),
    (3092, 4112, 2, 0, 373408),
    (4112, 6152, 2, 0, 331093),
    (6152, 8192, 2, 0, 289828),
    (8192, 10240, 2, 0, 257294),
    (10240, 12288, 2, 0, 230494),
    (12288, 16384, 2, 0, 194560),
    (16384, 24576, 1, 94, 0),
    (24576, 31744, 1, 41, 58),
    (31744, 35328, 2, 270, 0),
    (35328, 38912, 1, 54, 149),
    (38912, 53248, 1, 106, 870),
    (53248, 81920, 1, 94, 2442),
    (81920, 104448, 1, 31, 5252),
    (104448, 126976, 1, 0, 11109),
    (126976, 172032, 1, 0, 24902),
    (172032, 217088, 1, 0, 48970),
    (217088, 262144, 1, 0, 81011),
    (262144, 307200, 1, 0, 121411),
    (307200, 352256, 1, 0, 169039),
    (352256, 397312, 1, 0, 222007),
    (397312, 442368, 1, 0, 283333),
]


def positive_on_interval(poly, left, right):
    """Certify positivity for positive points in [left/4096, right/4096]."""
    if not poly:
        return False
    if left == 0:
        while poly[0] == 0:
            poly = Poly(list(poly)[1:])
    degree = poly.degree()
    homogeneous = Poly([a * DENOMINATOR**(degree - i) for i, a in enumerate(poly)])
    shifted = homogeneous(Poly([left, right - left]))
    return shifted[0] + sum(min(0, a) for a in list(shifted)[1:]) > 0


def positive_after_subdivision(poly, left, right):
    if positive_on_interval(poly, left, right):
        return
    middle = (left + right) // 2
    assert left < middle < right, (left, right)
    positive_after_subdivision(poly, left, middle)
    positive_after_subdivision(poly, middle, right)


def check_patch(determinants, lags, stride, left, right, scaled_r, scaled_s):
    # Store SCALE**j * b_j. The convention b_0=-1 accounts for the subtraction.
    prev, current = Poly(), -one
    for j, lag in enumerate(lags, 1):
        prev, current = current, SCALE**j * lag + scaled_r * current + SCALE * scaled_s * prev
        assert positive_on_interval(current, left, right), ('recurrence', left, right, j)

    for n in range(BASE_INDEX, BASE_INDEX + 2 * stride):
        assert positive_on_interval(determinants[n], left, right)
    for n in range(BASE_INDEX + 2 * stride, BASE_INDEX + 107 * stride):
        difference = (SCALE * determinants[n]
                      - scaled_r * determinants[n - stride]
                      - scaled_s * determinants[n - 2 * stride])
        assert positive_on_interval(difference, left, right), ('initial difference', left, right, n)


def check_endpoint(lags, rows):
    # Recurrence coefficients for U_n=(-1)^n F_n(108), sampled at stride four.
    endpoint = 108
    step = 4
    r = 367_376_368
    values = [(-1)**n * row(endpoint) for n, row in enumerate(rows)]
    traces = traces_from_lags([Poly([(-1)**i * p(endpoint)]) for i, p in enumerate(lags, 1)],
                               len(lags) * step)
    previous = -1
    for lag in lags_from_traces(traces[::step]):
        previous = lag[0] + r * previous
        assert previous > 0
    assert min(values[:65]) > 0
    assert all(values[n] - r * values[n - step] > 0 for n in range(step, 65))


def main():
    lags, rows = construct_recurrence()
    determinants = [Poly()] + [rows[n]**2 - rows[n - 1] * rows[n + 1]
                                for n in range(1, len(rows) - 1)]
    for n, bound in enumerate((2, 7, 14, 20, 27, 33, 38), 1):
        assert (-1)**n * rows[n](bound) > 0
        positive_after_subdivision(determinants[n], 0, bound * DENOMINATOR)

    traces = traces_from_lags(lags, 2 * 105 * 2)
    exterior_traces = [exact_divide(traces[i]**2 - traces[2 * i], 2) for i in range(211)]
    exterior_lags = {k: lags_from_traces(exterior_traces[:105 * k + 1:k]) for k in (1, 2)}
    check_patch(determinants, exterior_lags[1], 1, 0, 32, Poly(), 10 * SCALE * x)
    previous = 32
    for left, right, stride, r, s in PATCHES:
        assert left == previous and right > left
        check_patch(determinants, exterior_lags[stride], stride, left, right,
                    r * x**stride, s * x**(2 * stride))
        previous = right
    assert previous == 108 * DENOMINATOR
    check_endpoint(lags, rows)
    print('Cap four: all 32 interval patches and all boundary signs certified.')


if __name__ == '__main__':
    main()
