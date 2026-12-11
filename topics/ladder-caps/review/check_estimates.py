"""Independent exact arithmetic audit of the large-cap ladder proof.

Run with Python and SymPy 1.14.0. The transitions are reconstructed from
coloured, connected frontier components and the eight choices of new edges.
"""

from fractions import Fraction as F
from itertools import product

import sympy as sp

u, t, v, w, x, y = sp.symbols("u t v w x y")

# (component labels, colours, pre-existing incident-edge flags)
states = (
    ((0, 1), (0, 0), (0, 0)),
    ((0, 1), (0, 0), (1, 0)),
    ((0, 1), (0, 0), (1, 1)),
    ((0, 0), (0, 0), (1, 1)),
    ((0, 1), (1, 0), (0, 0)),
    ((0, 1), (1, 0), (0, 1)),
    ((0, 0), (1, 1), (1, 1)),
    ((0, 1), (1, 1), (0, 0)),
)


def transition(old, palettes):
    components, colours, active = old
    index = len(colours)
    candidates = [(index, index + 1)]
    candidates += [(i, index + i) for i in range(index)]
    row = [0] * 8
    for palette in palettes:
        for chosen in product((False, True), repeat=len(candidates)):
            labels = list(components) + [index, index + 1]
            activity = list(active) + [False, False]
            new_colours = colours + palette
            marked_edges = 0
            for on, (a, b) in zip(chosen, candidates):
                if not on:
                    continue
                if new_colours[a] != new_colours[b]:
                    break
                marked_edges += new_colours[a]
                labels = [labels[a] if lab == labels[b] else lab for lab in labels]
                activity[a] = True
            else:
                exiting_labels = set(labels[:index]) - set(labels[index:])
                exiting_marked = sum(new_colours[labels.index(lab)] for lab in exiting_labels)
                if (1 in palette and exiting_marked) or exiting_marked > 1:
                    continue
                exiting_black_active = sum(
                    any(on and label == lab and c == 0
                        for on, label, c in zip(activity, labels, new_colours))
                    for lab in exiting_labels
                )
                new_active = [
                    any(on and lab == labels[j] for on, lab in zip(activity, labels))
                    for j in range(index, index + 2)
                ]
                joined = labels[-1] == labels[-2]
                marks = sum(palette)
                if marks == 0:
                    state = 3 if joined else sum(new_active)
                elif marks == 1:
                    state = 4 + new_active[palette.index(0)]
                else:
                    state = 6 if joined else 7
                row[state] += u**marked_edges * t**exiting_black_active
    return [sp.expand(entry) for entry in row]


colours_free = ((0, 0),)
colours_marked = ((1, 0), (0, 1), (1, 1))
M = sp.Matrix([transition(old, colours_free)[:4] for old in states[:4]])
T = sp.Matrix([transition(old, colours_marked)[4:] for old in states[4:]])
R = sp.Matrix([transition(old, colours_marked)[4:] for old in states[:4]])
X = sp.Matrix([transition(old, colours_free)[:4] for old in states[4:]])
B = sp.Matrix([transition(((), (), ()), colours_free)[:4]])
A0 = sp.Matrix([transition(((), (), ()), colours_marked)[4:]])
V = sp.Matrix([1, t, t*t, t])
W0 = sp.Matrix([1, t, 1, 0])
assert M == sp.Matrix([[1,2,1,4],[t,1+t,1,2+2*t],[t**2,2*t,1,1+2*t+t*t],[t,2,0,4+t]])
assert T == sp.Matrix([[u,u,u*u,u],[u*t,u,u*u*t,u*t],[2*u,0,3*u*u+u**3,2*u],[0,0,u**3,u*u]])
assert R == sp.Matrix([[2,2,u,1],[2*t,t+1,u*t,t],[2*t*t,2*t,u*t*t,t*t],[2*t,2,u*t,t]])
assert X == sp.Matrix([[1,1,0,2],[t,1,0,t+1],[1,0,0,1],[0,0,0,0]])
assert B == sp.Matrix([[1,0,0,1]]) and A0 == sp.Matrix([[2,0,u,1]])

# Instead of evaluating the eigenvectors, compute the pole directly from the adjugate.
free = v * sp.eye(4) - M
signed_free = (23 * sp.eye(4) - M.subs(t, -1)).inv()
a = A0 + B * signed_free * R.subs(t, -1)
b = W0.subs(t, -1) + X.subs(t, -1) * signed_free * V.subs(t, -1)
pole_matrix = 23 * sp.eye(4) - T.subs(t, -1)
determinant = sp.Poly(pole_matrix.det(), u)
source = sp.Poly((a * pole_matrix.adjugate() * b)[0], u)
lo, hi = F("2.0166"), F("2.0167")
assert determinant.eval(lo) > 0 > determinant.eval(hi)


def polynomial_interval(poly, low, high):
    # Expand about the rational midpoint, then bound every nonconstant term.
    middle = (low + high) / 2
    width = (high - low) / 2
    symbol, = poly.gens
    shifted = sp.Poly(poly.as_expr().subs(symbol, symbol + middle), symbol)
    center = F(shifted.nth(0))
    error = sum(abs(F(shifted.nth(j))) * width**j for j in range(1, shifted.degree()+1))
    return center - error, center + error


a_low, a_high = polynomial_interval(source, lo, hi)
f_low, f_high = polynomial_interval(-determinant.diff(), lo, hi)
assert 0 < a_low < a_high and 0 < f_low < f_high
pole_low = a_low/(hi*(hi-1)*f_high)
pole_high = a_high/(lo*(lo-1)*f_low)
assert F("0.05") < pole_low < pole_high < F("0.053")
print("adjugate pole, coefficient divided by r-1:", float(pole_low), float(pole_high))

# Generate the moments by successively solving the one linear equation for
# each new coefficient. Compute log series by the scalar log(1+z) expansion.
D = sp.Poly(free.det().subs(t, 1+w), v, w)
N = sp.Poly((B * free.adjugate() * V)[0].subs(t, 1+w), v, w)
N_MOMENTS = 6


def product_truncated(a, b):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(N_MOMENTS+1)]


def power_series(poly):
    answer = [F(0)] * (N_MOMENTS + 1)
    for (deg_v, deg_w), coefficient in poly.terms():
        if deg_w > N_MOMENTS:
            continue
        power = [F(1)] + [F(0)] * N_MOMENTS
        for _ in range(deg_v):
            power = product_truncated(power, lam)
        for i in range(deg_w, N_MOMENTS+1):
            answer[i] += F(coefficient)*power[i-deg_w]
    return answer


lam = [F(8)] + [F(0)] * N_MOMENTS
slope = F(D.diff(v).eval({v: 8, w: 0}))
for order in range(1, N_MOMENTS+1):
    lam[order] = -power_series(D)[order] / slope
assert power_series(D) == [0] * (N_MOMENTS+1)


def log_series(series):
    delta = [F(0)] + [a/series[0] for a in series[1:]]
    total = [F(0)] * (N_MOMENTS+1)
    power = [F(1)] + [F(0)] * N_MOMENTS
    for exponent in range(1, N_MOMENTS+1):
        power = product_truncated(power, delta)
        total = [a + F((-1)**(exponent+1), exponent)*b for a,b in zip(total, power)]
    return total


U = sp.Poly(sp.Rational(".16")-sp.Rational("2.3")*x+sp.Rational("5.814")*x*x-sp.Rational("5.417")*x**3, x)
Q = sp.Poly(U.as_expr().subs(x, 4*y*(1-y)), y)
coeff = [F(Q.nth(i)) for i in range(N_MOMENTS+1)]
weights = [(-1)**(i+1)*i*c for i,c in enumerate(coeff)]
log_lambda = log_series(lam)
log_num = log_series(power_series(N))
log_slope = log_series(power_series(D.diff(v)))
u0 = coeff[0] + sum(a*b for a,b in zip(weights, log_lambda))
u1 = sum(a*(b-c-d) for a,b,c,d in zip(weights, log_num, log_lambda, log_slope))
amp = sum(i*abs(c)*10**i for i,c in enumerate(coeff))
n = 107
margin_upper = u0 + (u1+amp*(1760*F(".76")**n+16*F(5,12)**n))/n
assert F("-.818474") < u0 < F("-.818473")
assert F("1.228496") < u1 < F("1.228497")
assert amp == F("2647102264.8")


def log_interval(z, terms=120):
    q = (z-1)/(z+1)
    truncated = sum(2*q**(2*i+1)/(2*i+1) for i in range(terms))
    error = 2*abs(q)**(2*terms+1)/((2*terms+1)*(1-q*q))
    return (truncated-error, truncated) if q < 0 else (truncated, truncated+error)


lo_log, hi_log = log_interval(F(9,20))
assert margin_upper < lo_log
print("moment bound at n=107 and lower logarithm target:", float(margin_upper), float(lo_log))

nodes = (F(1,5), F(9,10))
h = sp.Matrix([[node**i for i in range(4)] for node in nodes] +
              [[0] + [i*node**(i-1) for i in range(1,4)] for node in nodes])
inv = h.inv()
arguments = [(a/2,b/2) for a,b in (log_interval(1-node) for node in nodes)]
arguments += [(F(-1,2)/(1-node),)*2 for node in nodes]
for i, row in enumerate(inv.tolist()):
    upper = sum(max(F(coefficient)*a, F(coefficient)*b)
                for coefficient,(a,b) in zip(row, arguments))
    assert upper < F(U.nth(i))

# Recompute all induced norms from independently constructed transitions.
def modulus(matrix, specialization):
    return [[abs(F(sp.sympify(a).subs(specialization))) for a in row]
            for row in matrix.tolist()]


def mixed(matrix, input_weights, output_weights, specialization):
    return max(sum(a*b for a,b in zip(row, input_weights))/F(weight)
               for row,weight in zip(modulus(matrix, specialization), output_weights))


def weighted_bound(c, sign, L, q, LM, m):
    spec = {u: c, t: sign}
    assert mixed(M, m, m, spec) <= LM
    assert mixed(T, q, q, spec) <= L
    avec = sum(a*b for a,b in zip(modulus(A0, spec)[0], q))
    bvec = sum(a*b for a,b in zip(modulus(B, spec)[0], m))
    wvec = max(a[0]/b for a,b in zip(modulus(W0, spec), q))
    vvec = max(a[0]/b for a,b in zip(modulus(V, spec), m))
    prefix = avec + bvec*mixed(R, q, m, spec)/(L-LM)
    suffix = wvec + vvec*mixed(X, m, q, spec)/(L-LM)
    return prefix*suffix/L


m = [1000,276,386,770]
C1 = weighted_bound(F(9,8), -1, F(53,8), [358,358,1000,266], F(51,10), m)
C2 = weighted_bound(F(4), -1, F(119), [168,168,1000,625], F(51,10), m)
C3 = weighted_bound(F(5,4), 1, F(33,4), [337,337,1000,293], F(8), [1,1,1,1])
print("weighted constants:", *(float(a) for a in (C1,C2,C3)))
assert C1 < 36 and C2 < F(".286") and C3 < 200
row_ratio1, row_ratio2, hypoth_ratio = F(53,184), F(119,23), F(18,115)
assert C1/((F(9,8)-1)*(1-row_ratio1)) < 400
assert C2*row_ratio2/((4-1)*(row_ratio2-1)) < F(".119")
assert F(1,2)/(1-hypoth_ratio) < F(".593")
assert (hi/F(9,8))**2*row_ratio1 < F(".963")**2
assert (hi/4)**5*row_ratio2**2 < F(".975")**5
assert hi**5*hypoth_ratio**2 < F(".961")**5
assert hi/F(5,2) < F(".807")
assert (F(33,4)/(8*F(5,4)**2*F(".9")))**3*F("1.1") < F(".76")**3
for cap in range(266, 10001):
    left, right = (2*cap+4)//5, cap//2
    assert 107 <= left <= right
    assert 5*(left-1) < 2*cap <= 5*left
    assert 2*right <= cap < 2*(right+1)
s = 266
error = 10000*F(".807")**s+400*F(".963")**s+F(".119")*F(".975")**s+F(".593")*F(".961")**s
assert error < F(1,20)
print("closing error sum at s=266:", float(error))

# A finite stress test at and above the cutoff. Propagate three phases in
# lockstep instead of summing separately over the two interval boundaries.
def monomials(matrix):
    return [[[(exponent, int(value)) for (exponent,), value in
              sp.Poly(a.subs(t, -1), u).terms() if value]
             for a in row] for row in matrix.tolist()]


def update(destination, source, transfer):
    for poly, row in zip(source, transfer):
        for dst, terms in zip(destination, row):
            for exponent, value in terms:
                for k, coefficient in enumerate(poly):
                    dst[exponent+k] += coefficient*value


def start(matrix):
    return [[int(poly.nth(k)) for k in range(2)]
            for poly in (sp.Poly(a, u) for a in matrix)]


def evaluate(row, final):
    return [sum(c*int(a.subs(t, -1)) for c,a in zip(col,final))
            for col in zip(*row)]


first_cap, last_cap = 266, 400
m_free, m_enter, m_mark, m_exit = [monomials(a) for a in (M,R,T,X)]
pre, middle, post = start(B), start(A0), [[0]*2 for _ in range(4)]
witnesses = {}
for length in range(2, last_cap // 2 + 1):
    # More than one oversized component is impossible in the entire
    # interval where we test a row, so the signed correction is exact.
    degree = 3*length-2
    new_pre, new_middle, new_post = ([[0]*(degree+1) for _ in range(4)] for _ in range(3))
    update(new_pre, pre, m_free)
    update(new_middle, pre, m_enter)
    update(new_middle, middle, m_mark)
    update(new_post, middle, m_exit)
    update(new_post, post, m_free)
    pre, middle, post = new_pre, new_middle, new_post
    signed_free = evaluate(pre, V)[0]
    coefficients = [a+b for a,b in zip(evaluate(middle, W0), evaluate(post, V))]
    signed_tail = 0
    for cap in range(degree-1, 2*length-1, -1):
        signed_tail += coefficients[cap+1]
        if (first_cap <= cap <= last_cap and 2*cap <= 5*length and
                4*abs(signed_free+signed_tail)*5**length > 18**length):
            witnesses.setdefault(cap, length)
assert len(witnesses) == last_cap-first_cap+1
print("finite stress test: every cap 266–400 has a signed-endpoint witness")
print("first signed-endpoint witness at cap 266:", witnesses[266], "columns")
