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



def positive(poly, lo, ld, hi, hd):
    # Evaluate (hd+ld*y)^deg p((hi+lo*y)/(hd+ld*y)) by a divide-and-conquer split.
    u, v = Poly([hi,lo]), Poly([hd,ld])
    def rec(cs):
        if len(cs) == 1:
            return Poly([cs[0]]), u, v
        j = len(cs)//2
        a, b, c = rec(cs[:j])
        d, e, f = rec(cs[j:])
        return a*f + b*d, b*e, c*f
    assert poly
    q = rec(list(poly))[0]
    assert q[0] > 0 and min(q) >= 0

def main():
    assert __debug__, "Run with assertions enabled"
    lags, rows = construct_recurrence()
    D = [Poly()] + [rows[n]**2 - rows[n-1]*rows[n+1] for n in range(1,len(rows)-1)]
    for i,bound in enumerate([2,7,14,20,27,33,38],1):
        positive(D[i],0,1,bound,1)
        assert (-1)**i * rows[i](bound) > 0
    check_endpoint(lags,rows)
    traces = traces_from_lags(lags,420)
    exterior = [exact_divide(traces[i]**2-traces[2*i],2) for i in range(211)]
    for region,k,r,s in [
        ((0,1,1,100),1,Poly(),160*x),
        ((1,100,4,1),2,2+64*x+640*x**2,Poly()),
        ((4,1,10,1),1,94*x,Poly()),
        ((10,1,108,1),1,64*x,18*x**4-80*x**3),
    ]:
        a,b = Poly(),-one
        for j,p in enumerate(lags_from_traces(exterior[:105*k+1:k]),1):
            a,b = b,16**j*p+r*b+16*s*a
            positive(b,*region)
        for n in range(8,8+107*k):
            q = 16*D[n]
            if n>=8+2*k:
                q -= r*D[n-k]+s*D[n-2*k]
            positive(q,*region)
        print("Verified interval",region,"stride",k)
    print("Verified 962 polynomial sign tests and boundary checks.")

if __name__ == '__main__':
    main()
