"""Independent run-equation tests using paths and cycles. Python 3.10+."""
from itertools import permutations

N = 4
P = 3
STAR = -1
# Site -1 is the minimizer. It is the last entry of the label and lift lists.


def flows():
    """Each simple source-to-sink path and each simple directed cycle once."""
    for size in range(N+1):
        for seq in permutations(range(N), size):
            yield (STAR,) + seq + (N,)
            if size >= 2 and seq[0] == min(seq):
                yield seq + (seq[0],)


def check(seq, j, r):
    """Allow a path to bypass the run. Cycles have no terminal demand."""
    run = range(j, r+1)
    edges = list(zip(seq, seq[1:]))
    for i, l in edges:
        if 0 <= i < j and l in run:
            return 0
        if i in run and l not in run and not (i == r and l > r):
            return 0
    demand = int(seq[-1] == N)
    alpha = int(seq[0] == STAR and seq[1] in run)
    exits = [l for i, l in edges if i in run and l not in run]
    returns = [i for i, l in edges if i > r and l in run]
    m = len(exits)
    assert m == alpha + len(returns)
    tests = 0
    # Affine basis in h, linear basis in the start and distinct gradient slots.
    for long_step in range(-1, N):
        h = [1 + (i == long_step) for i in range(N)]
        H = sum(h[j:r+1])
        t = h[r] - 1
        for slot in [STAR, *range(j+1), *range(r+1, N+1)]:
            X = int(slot == STAR)
            g = [int((j if i in run else i) == slot) for i in range(N+1)] + [0]

            def trial(z, step):
                # Start z, common run displacement step. Use the original
                # interpolation form multiplied by 2P to avoid fractions.
                v = [u + step * (i in run) for i, u in enumerate(g)]
                x = z
                y = []
                for i in range(N):
                    y.append(x - v[i])
                    x -= h[i] * v[i]
                y.extend([x-v[N], 0])
                arc_sum = sum(v[l] * (y[i] - y[l]) for i, l in edges)
                return z*z - demand * P * v[N]**2 + 2*P * arc_sum, y

            mid, y = trial(X, 0)
            w = demand * g[N] - sum(g[l] - g[i] for i, l in edges if i >= j)
            direction = sum(g[j] - g[l] for l in exits)
            derivative = -m*y[r] + sum(y[i] for i in returns) + H*w - t*direction
            plus, minus = trial(X, 1)[0], trial(X, -1)[0]
            assert plus - minus == 4*P * derivative
            assert plus + minus - 2*mid == 2*P * (2*H*alpha - 2*t*m)
            # Read the cross term independently. The start Hessian is 1/P.
            cross = trial(X+1, 1)[0] - trial(X+1, 0)[0] - plus + mid
            assert cross == -2*P * alpha
            for_start = trial(X + P*alpha, 1)[0] + trial(X - P*alpha, -1)[0]
            assert for_start - 2*mid == 2*P * (2*H*alpha - 2*t*m - P*alpha**2)
            tests += 1
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    counts = [0, 0]
    total = 0
    for j in range(N):
        for r in range(j, N):
            for seq in flows():
                n = check(seq, j, r)
                if n:
                    counts[int(seq[0] != STAR)] += 1
                    total += n
    print("Run and path pairs", counts[0])
    print("Run and cycle pairs", counts[1])
    print("Scalar probes", total)
