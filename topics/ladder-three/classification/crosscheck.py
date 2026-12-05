from collections import defaultdict
from flint import fmpz_poly as P


def rows(s, N):
    dp = {(0, 0): P([1])}
    t = P([0, 1])
    for n in range(1, N + 1):
        out = defaultdict(P)
        for (a, b), v in dp.items():
            for mask in range(2 if n == 1 else 8):
                u, w, h = mask >> 2, mask >> 1 & 1, mask & 1
                if b < 0:
                    closed = int(not (u or w))
                    if u and w:
                        z = (a + 2 + h, -1)
                    elif h:
                        z = ((a + 1 if u or w else 0) + 1, -1)
                    else:
                        z = ((a + 1) * u, (a + 1) * w)
                else:
                    closed = int(a > 0 and not u) + int(b > 0 and not w)
                    i, j = u * (a + 1), w * (b + 1)
                    z = (i + j + 1, -1) if h else (i, j)
                if max(z) <= s:
                    out[z] += v * t**closed
        dp = out
        yield sum((v * t ** (int(a > 0) + int(b > 0)) for (a, b), v in dp.items()), P())


def inter(p, q):
    while p.degree() > 0:
        a = p.leading_coefficient()
        r = (
            p
            * (
                a * q.leading_coefficient() * P([0, 1])
                + (q[q.degree() - 1] * a - p[p.degree() - 1] * q.leading_coefficient())
            )
            - q * a * a
        )
        if r.degree() != p.degree() - 1 or r.leading_coefficient() <= 0:
            return False
        p, q = r // r.content(), p
    return True


def uncap(N):
    dp = {(0, 0): P([1])}
    t = P([0, 1])
    for n in range(1, N + 1):
        out = defaultdict(P)
        for (a, b), v in dp.items():
            for mask in range(2 if n == 1 else 8):
                u, w, h = mask >> 2, mask >> 1 & 1, mask & 1
                closed = (
                    int(not (u or w))
                    if b < 0
                    else int(a > 0 and not u) + int(b > 0 and not w)
                )
                z = (1, -1) if h or (b < 0 and u and w) else (u, w)
                out[z] += v * t**closed
        dp = out
        yield sum((v * t ** (int(a > 0) + int(b > 0)) for (a, b), v in dp.items()), P())


if __name__ == "__main__":
    from components import rows as independent
    from pathlib import Path
    import json
    from flint import fmpq_poly, fmpq

    data = json.loads(Path(__file__).with_name("witnesses.json").read_text())
    for v in data["laguerre"]:
        n = v["length"]
        q = fmpq_poly(list(rows(v["cap"], n))[-1])
        d = q.derivative()
        assert list(q) == v["coefficients"]
        assert (
            (d * d - q * d.derivative())(fmpq(v["a"], v["b"])) * v["b"] ** (2 * n - 2)
            == v["numerator"]
            < 0
        )
    for s in range(1, 7):
        p = P([1])
        for (n, a), q in zip(independent(s, 85), rows(s, 85)):
            assert list(q) == a
            assert inter(p, q) == (s != 6 or n != 85)
            p = q
        print(s, "through length", n, "checked")
    p = P([1])
    for n, q in enumerate(uncap(110), 1):
        assert q(1) == 2 ** (3 * n - 2) and inter(p, q)
        p = q
    print("Unrestricted edge subsets through length", n, "checked")
