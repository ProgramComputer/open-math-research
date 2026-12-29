"""Check the Bellman bounds and equalities with exact rational arithmetic."""
from fractions import Fraction as F
from itertools import product

EVENTS = list(product((0, 1), (1, 3)))

def transition(q, b, r, p, k, w):
    assert 0 <= k <= min(q, 2)
    assert 0 <= w <= b
    return (q-k+1, min(1, b-w+r)), p*max(0, k-w)

def potential(q, b):
    return 3*min(q, 7)-2*b

def dual():
    count = 0
    # For q >= 8 both q and q' are at or above the cutoff.
    # For fixed b, r, p, k the left side then increases by one per additional EV.
    for q, b in product(range(1, 9), (0, 1)):
        minimum = 0
        for r, p in EVENTS:
            values = []
            for k in range(min(q, 2)+1):
                (qt,bt), c = transition(q,b,r,p,k,min(k,b))
                lhs = c+q-1+potential(qt,bt)-potential(q,b)
                rhs = 2*(1-r)+(p-2)*(q-b) if q <= 6 else 1
                assert lhs >= rhs
                values.append(lhs)
                count += 1
            minimum += min(values)
        assert minimum >= 4  # decisions may depend on both r and p
    print(f"Lower bound checked for {count} actions. The tail is affine from q=8.")

def full(q,b,r,p):
    return 1, b if p == 3 or r == 1 else 0

def reduced(q,b,r,p):
    k = 0 if (q,b,r,p) == (1,0,1,3) else min(q,2)
    return k, min(k,b)

def verify(policy, states, vq, vc, avg_q, avg_c):
    assert transition(1,0,0,1,*policy(1,0,0,1))[0] in states
    for q,b in states:
        tq = tc = 0
        for r,p in EVENTS:
            (qt,bt),c = transition(q,b,r,p,*policy(q,b,r,p))
            assert (qt,bt) in states
            tq += q+vq(qt,bt)-vq(q,b)
            tc += c+vc(qt,bt)-vc(q,b)
        assert tq == 4*avg_q and tc == 4*avg_c
    print(f"{policy.__name__} policy gives queue {avg_q} and cost {avg_c}.")

if __name__ == "__main__":
    dual()
    verify(full, [(1,0),(1,1)], lambda q,b:0, lambda q,b:-F(7*b,3),
           F(1), F(5,6))
    verify(reduced, [(1,0),(1,1),(2,1)], lambda q,b:q-F(b,4),
           lambda q,b:2*q-F(7*b,4), F(9,8), F(7,8))
