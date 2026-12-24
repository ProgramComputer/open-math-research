"""Exact finite part for path powers. Run with Python 3.8+."""
from math import comb


def verify():
    cases = 0
    for k in range(2, 64):
        q = max(u for u in range(k // 3 + 1) if 3*u + (u % 4 >= 2) <= k)
        h = int(q % 4 >= 2)
        loss, rem = divmod(3*q*(3*q + 1) + 2*h, 4)
        assert not rem
        # A repeated length a contributes ceil((n - 2a)/2) in addition
        # to the translates of triples with distinct lengths.
        special = {2: ([], 1), 6: ([(1, 5)], 2),
                   8: ([(1, 6), (2, 3)], 4),
                   9: ([(1, 6), (2, 3)], 4)}
        if k in special:
            pairs, a = special[k]
            spans = [j for u, v in pairs for j in (u, v, u + v)] + [a, 2*a]
            assert len(set(spans)) == len(spans) and min(spans) >= 1 and max(spans) <= k
            slope = 2*len(pairs) + 1
            intercept = 2*sum(u + v for u, v in pairs) + 2*a
        else:
            slope, intercept = 2*q, 2*loss
        # Under the parity cut the cover has slope floor(k/2).
        # The affine bound 2P >= slope*n - intercept suffices from n=128.
        assert slope >= k//2
        if k == 6:
            same = [sum((x//4)%2 == ((x+i)//4)%2 for x in range(8))
                    for i in range(1, 7)]
            assert 8*slope >= sum(same)
            assert 8*(slope*128 - intercept) >= sum((128-i)*v for i, v in enumerate(same, 1))
        else:
            assert slope*128 - intercept >= sum(128-i for i in range(2, k+1, 2)), k
        for n in range(k+1, 128):
            t = sum((n-i)*(i-1) for i in range(2, k+1))
            assert t == (n-k)*comb(k, 2) + comb(k, 3)
            p = max((t+n-1)//n, q*n-loss)
            if k in special:
                p = max(p, sum(n-u-v for u, v in pairs) + (n-2*a+1)//2)
            c = sum(n-i for i in range(2, k+1, 2))
            if k == 6:
                c = min(c, sum((n-i)*v for i, v in enumerate(same, 1))//8)
            assert c <= 2*p, (n, k, c, p)
            cases += 1
    print(f"PASS {cases} finite pairs, 62 affine tails")


if __name__ == '__main__':
    verify()
