"""Independent exact interval regression for two-node DECO-II/KT.

Run with python3 check.py. Only Python standard-library integer arithmetic
and fractions enter the comparisons. The printed decimal endpoints are
rounded outwards. This finite regression is separate from the general proof.
"""

from fractions import Fraction as Q
from math import comb, factorial, isqrt, prod

D = 1 << 224
ZERO = (Q(0), Q(0))


def check(test, message):
    if not test:
        raise ArithmeticError(message)


def arctan(n, terms):
    return sum(Q((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(terms))


# Machin's identity and alternating series.
PI_LO = (16*arctan(5, 52) - 4*arctan(239, 17))*D // 1
PI_HI = (16*arctan(5, 53) - 4*arctan(239, 16))*D // 1 + 1


def multiply(A, B):
    return tuple(tuple(sum(row[i] * B[i][j] for i in range(2))
                       for j in range(2)) for row in A)


def gossip(states, count):
    # Binary powering of the integer numerator of W. No eigenspace formula.
    P = ((1, 0), (0, 1))
    W = ((3, 1), (1, 3))
    h = count
    while h:
        if h % 2:
            P = multiply(P, W)
        h //= 2
        W = multiply(W, W)
    return tuple(tuple(Q(c, 4**count) for c in z) for z in multiply(P, states))


def potential(j, z):
    """Enclose F_j(||z||) using the reflection identity for Gamma."""
    norm2 = sum(c * c for c in z)
    check(norm2 <= j*j, "state outside KT domain")
    # Round r=||z|| to the nearest integer a and check its parity.
    root = isqrt(norm2.numerator * D**2 // norm2.denominator)
    a = (root + D // 2) // D
    check((j-a) % 2 == 0, "not near a KT lattice point")
    m, k = (j+a)//2, (j-a)//2
    # For s=a-r the Gamma formula is
    # prod_i(2i+1-s) prod_h(2h+1+s) / (j! cos(pi*s/2)),
    # with i<m and h<k. Use alternating Taylor bounds on the cosine.
    lo = a * D - root - 1
    hi = a * D - root
    u = Q(max(0, lo, -hi)*PI_LO, 2*D**2)**2
    v = Q(max(-lo, hi)*PI_HI, 2*D**2)**2
    check(0 <= u <= v < 1 and -D < lo <= hi < D, "invalid reflection bounds")
    cos_hi = 1-u/2+u**2/24
    cos_lo = 1-v/2+v**2/24-v**3/720
    lower = prod((2*i+1)*D - hi for i in range(m)) * prod(
        (2*i+1)*D + lo for i in range(k))
    upper = prod((2*i+1)*D - lo for i in range(m)) * prod(
        (2*i+1)*D + hi for i in range(k))
    den = factorial(j) * D**j
    L = lower*D*cos_hi.denominator // (den*cos_hi.numerator)
    U = -((-upper*D*cos_lo.denominator) // (den*cos_lo.numerator))
    return Q(L, D), Q(U, D)


def scale(b, interval):
    u, v = interval
    return (b*u, b*v) if b >= 0 else (b*v, b*u)


def predict(t, z):
    f = potential(t-1, z)
    return tuple(scale(Q(c, t), f) for c in z)


def evaluate(pieces, prediction, local):
    # A piece is (horizontal slope, vertical slope, affine offset).
    values = []
    for a, b, c in pieces:
        check(a*a + b*b <= 1, "not 1-Lipschitz")
        x = scale(a, prediction[0])
        y = scale(b, prediction[1])
        values.append((x[0]+y[0]+c, x[1]+y[1]+c))
    lo = max(v[0] for v in values)
    hi = max(v[1] for v in values)
    feedback = None
    if local:
        candidates = [p[:2] for p, (_, u) in zip(pieces, values) if u >= lo]
        check(len(candidates) == 1, "no certified unique local gradient")
        feedback = candidates[0]
    return (lo, hi), feedback


def prescribed_losses(n, B):
    M = n+2
    d = Q(1, 2**B * 32*M*M)
    e = d*d
    A = Q(M-1, M) * Q(comb(2*M-2, M-1), 2**(M-1))

    def pieces(t, sign):
        if t <= n:
            return [(-1, 0, 0)]
        if t == M-1:
            return [(e-1, -sign*d, 0)]
        if t == M:
            return [(-1, 0, 0), (0, -sign, -A)]
        if t <= 2*M:
            return [(1, 0, 0)]
        # Extra round for a hindsight minimizer at the origin.
        return [(-e, 0, 0)]

    return [tuple(pieces(t, sign) for sign in (1, -1))
            for t in range(1, 2*M+2)]


def replay(n, B, schedule):
    losses = prescribed_losses(n, B)
    M = n+2
    counts = [schedule(t) for t in range(1, 2*M+2)]
    states = (ZERO, ZERO)
    regret = [Q(0), Q(0)]
    total_slope = [Q(0), Q(0)]
    for t, (costs, q) in enumerate(zip(losses, counts), 1):
        bets = [predict(t, z) for z in states]
        updated = []
        for i, f in enumerate(costs):
            # Evaluate the comparator directly, including the optional round.
            comparator, grad0 = evaluate(f, (ZERO, ZERO), True)
            check(comparator == ZERO, "loss at comparator")
            for h in (0, 1):
                total_slope[h] += Q(grad0[h], 2)
            for j, pred in enumerate(bets):
                interval, grad = evaluate(f, pred, i == j)
                for h in (0, 1):
                    regret[h] += Q(interval[h] - comparator[1-h], 4)
                if i == j:
                    updated.append(tuple(x - g for x, g in zip(states[i], grad)))
        if t == 2*M:
            original = tuple(regret)
        if t <= 2*M:
            states = gossip(updated, q)
    check(total_slope == [0, 0], "appended comparator is not stationary")
    check(regret[0] >= original[0], "appended payment could be negative")
    H = Q(comb(2*M, M), 2**M)
    bound = H / (1024 * M**3 * 4**B)
    check(bound >= Q(2**M, 1024*M**3*(2*M+1)*4**B), "second bound")
    if counts[n] <= B:
        check(original[0] >= bound, "claimed lower bound")
    check(0 <= original[1] - original[0] < Q(1, 10**18), "wide interval")
    return counts[n], sum(counts[:2*M]), original


def endpoint(p):
    # p is an integer count of thousandths.
    return ("-" if p < 0 else "") + f"{abs(p)//1000}.{abs(p)%1000:03d}"


def main():
    tests = [
        (0, 0, "zero", lambda t: 0),
        (1, 3, "one", lambda t: 1),
        (62, 6, "one", lambda t: 1),
        (62, 6, "log", lambda t: t.bit_length()),
        (62, 6, "isolated", lambda t: 6 if t == 63 else 20),
        (62, 6, "linear", lambda t: 4*t),
        (94, 12, "uneven", lambda t: 12 if t == 95 else (t*t+3) % 29),
        (94, 40, "large", lambda t: 40),
    ]
    print(" n   B schedule   q(n+1)  total         R_2M(0) enclosure")
    for n, B, name, schedule in tests:
        count, total, (lo, hi) = replay(n, B, schedule)
        bounds = f"[{endpoint(lo*1000//1)}, {endpoint(-((-hi*1000)//1))}]"
        suffix = "" if count <= B else " (uncapped control)"
        print(f"{n:2d} {B:3d} {name:10s} {count:6d} {total:6d}   {bounds}{suffix}")


if __name__ == "__main__":
    main()
