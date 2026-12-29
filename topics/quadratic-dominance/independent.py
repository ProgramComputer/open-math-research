"""Independent exact checks for the quadratic dominant-strategy bound.

Run with Python 3.9+ and assertions enabled. No input files or dependencies.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial
from functools import cache

if not __debug__:
    raise RuntimeError("Enable Python assertions before running the checks.")


def choose(n, k):
    """Polynomial extension for interpolation at rational values of n."""
    a = F(1)
    for i in range(k):
        a *= n - i
    return a / factorial(k)


@cache
def resource(x, y, z, j):
    """Return coefficients of the deviation sum in increasing powers of t.

    Differentiate the expected resource potential along the diagonal.
    The potential for load K is the sum of a_m * choose(K,m), m=1,2,3.
    Each term counts subsets of m users present, split into common,
    D-only, and O-only users, with factors 1, t, and 1-t respectively.
    """
    result = [F(0)] * 3
    for m, coefficient in enumerate(((1,), (1, 1), (1, 3, 2))[j], start=1):
        for a in range(m+1):
            for b in range(m-a+1):
                c = m - a - b
                multiplicity = choose(z, a)*choose(x-z, b)*choose(y-z, c)
                for i in range(c+1):
                    degree = b+i
                    if degree:
                        result[degree-1] += (coefficient*multiplicity*degree
                                             *comb(c, i)*(-1)**i)
    return tuple(result)


def tests(x, y, z, j):
    constant, linear, quadratic = resource(x, y, z, j)
    return constant, constant+linear+quadratic, quadratic


def determinant(matrix):
    if not matrix:
        return 1
    return sum((-1)**j * a * determinant([row[:j]+row[j+1:] for row in matrix[1:]])
               for j, a in enumerate(matrix[0]))


def nullvector(rows):
    minors = [(-1)**j*determinant([r[:j]+r[j+1:] for r in rows])
              for j in range(len(rows)+1)]
    assert minors[0]
    return [F(v, minors[0]) for v in minors]


loads = [(0, 1), (1, 1), (2, 1), (239, 87)]
triples = [tests(x, y, 0, 2) for x, y in loads]
assert triples == [(-1,-1,0), (3,-3,0), (7,-1,-6), (1192313,8640719,3363456)]
rows = [[y**3, -x**3, p, q, -r] for (x,y),(p,q,r) in zip(loads,triples)]
L,N,A,B,G = [27945740*v for v in nullvector(rows)]
assert (N,A,B,G) == (12466934,11393069,16552671,1431820) and L == A+B
assert B>A>3*G>0 and B>N>0 and L>2*N and L-N == 3*(B-A)
assert L/N == F(13972870,6233467)
weights = [19794732*v for v in nullvector(list(zip(*triples)))]
assert weights == [19794732,1481899,1681728,3]
print("Recovered the tests and the positive weights from four load patterns.")


def slack(x,y,z,j):
    a,b,c = resource(x,y,z,j)
    return (L*y**(j+1) - N*x**(j+1) + (A-2*G)*a +
            (B-2*G)*(a+b+c) + 4*G*(a+b/2+c/4))


def P(y,w):
    return 64*slack(F(11*y+w,4), y, 0, 2)


# All identities have degree at most three in each input variable.
grid = (0, 1, 3, 7)
for x,y,z in product(grid,repeat=3):
    for j in range(3):
        p,q,r = tests(x,y,z,j)
        d = x-y
        assert p == (x-z)*(y+1)**j - (y-z)*y**j
        assert q == (x-z)*x**j - (y-z)*(x+1)**j
        assert r == (d*(d*d-3*(x+y-2*z)+2) if j==2 else 0)
    assert slack(x,y,z,0) == (L-N)*x
    e = y-x
    linear = slack(x,y,z,1) - (B-A)*z
    assert linear == (L-N)*x*x-(B-A)*x+L*x*e+B*e*(e-1)
    assert linear == (L-N)*y*y-(B-A)*y-(L-2*N)*y*e+(B-N)*e*e-A*e
    quad = slack(x,y,z,2)
    assert quad == ((B-A)*x*(x-1)*(3*x+1)+e*(e-1)*((B+G)*e+B-2*G)
                    +2*L*x*x*e+(A+3*B)*x*e*e-2*B*x*e
                    +z*(B-A)*(2*x+1)+2*(A-3*G)*e*(x-z))
    assert quad == slack(x,y,0,2)+z*(2*(B-3*G)*x-2*(A-3*G)*y+B-A)

for t,w in product(grid,repeat=2):
    assert P(t,w) == (2653917*w**3+(38550417*t+17181840)*w**2
                      +(-1700953*t*t+212893216*t+136470864)*w
                      +t*(60011*t*t-12086704*t+625081520))
    assert P(t+120,w) == (P(120,0)+316747760*t+1189933584*w+2653917*w**3
                          +9517256*t*t-195335504*t*w+4643231880*w*w
                          +t*(60011*t*t-1700953*t*w+38550417*w*w))
    assert P(t,-1) == (t-87)*(60011*t*t-5164794*t+1401643)
assert 120*1700953 < 212893216
assert 11*(38550417-7*2653917)>212893216 and 11*17181840>136470864
for a,b,c in [(60011,-12086704,625081520), (9517256,-195335504,4643231880),
              (60011,-1700953,38550417)]:
    assert a>0 and 4*a*c>b*b
zeros = []
for w in range(-10,-1):
    b = 1+(w-1)%4
    p0 = P(b,w)
    p1 = (P(b+1,w)-P(b-1,w))/2-60011
    p2 = (P(b+1,w)+P(b-1,w))/2-p0
    assert p0>=0 and 4*60011*p1>p2*p2
    if not p0:
        zeros.append(((11*b+w)//4,b))
    print("w, b, p0, p1, p2",w,b,p0,p1,p2)
assert zeros == [(1,1),(2,1)]
assert P(3,-1)>0 and P(83,-1)>0 and P(87,-1)==0
assert 60011*87**2-5164794*87+1401643>0 and 2*60011*87>5164794
print("Upper bound identities and equality cases passed.")


def check_game(n, game):
    """Count all choices of the D opponents among the other n-1 players.

    For fixed memberships of the focal player, partition the other players
    into U, V and neither. Count all choices with a in U and b in V.
    Transitivity on k-subsets means the average equals each exact cost.
    """
    def cost(take_D, k):
        total = F(0)
        for x,y,W in game:
            own = x if take_D else y
            if not own:
                continue
            u,v,r = x-int(take_D),y-int(not take_D),n-x-y
            assert min(u,v,r)>=0
            mass = contribution = 0
            for a in range(max(0,k-v-r),min(u,k)+1):
                for b in range(max(0,k-a-r),min(v,k-a)+1):
                    count = comb(u,a)*comb(v,b)*comb(r,k-a-b)
                    mass += count
                    contribution += count*(1+a+v-b)**2
            assert mass == comb(n-1,k)
            total += F(W*own*contribution,n*mass)
        return total
    D = [cost(True,k) for k in range(n)]
    O = [cost(False,k) for k in range(n)]
    costs = [(k*D[k-1] if k else 0) + ((n-k)*O[k] if k<n else 0)
             for k in range(n+1)]
    assert costs[0] == min(costs) > 0
    print(n, "players. Social costs at O and D", costs[0],costs[-1])
    return [d-o for d,o in zip(D,O)], costs


differences, costs = check_game(326,[(x,y,W) for (x,y),W in zip(loads,weights)])
assert (costs[0],costs[-1]) == (24933868,55891480)
assert costs[-1]/costs[0]==L/N and not any(differences)
experiment = [(0,1,51),(2,1,2),(5,2,1)]
diff7, costs7 = check_game(7,experiment)
assert (costs7[0],costs7[-1]) == (61,141) and 141*N>61*L
assert diff7[0]==diff7[-1]==0 and min(diff7[1:-1])>0
assert [sum(W*a for (x,y,W),a in zip(experiment,column))
        for column in zip(*(tests(x,y,0,2) for x,y,W in experiment))] == [0,0,-42]
print("Seven-player costs by D count", *costs7)
print("Seven-player deviation gaps by D-opponent count", *diff7)
print("All independent exact checks passed.")
