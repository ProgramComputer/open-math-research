"""Rational finite-moment bounds for hypothetical real-rooted capped rows."""

from fractions import Fraction as Q
from math import comb

N = 6


def pad(seq):
    return (list(seq) + [0] * N)[: N+1]


def add(*arrays):
    return [sum(values) for values in zip(*arrays)]


def scale(a, k):
    return [k * x for x in a]


def mul(a, b):
    return [sum(a[k] * b[n-k] for k in range(n+1)) for n in range(N+1)]


def div(a, b):
    out = []
    for n in range(N+1):
        out.append((a[n] - sum(b[k] * out[n-k] for k in range(1,n+1))) / Q(b[0]))
    return out


def derivative(a):
    return [(i+1) * a[i+1] for i in range(N)] + [0]


def logarithm_derivative(a):
    return div(derivative(a), a)


def polynomial_coeffs():
    # Component log majorant, expanded in y with x = 4 y (1-y).
    x = pad([0,4,-4])
    powers = [pad([1])]
    for _ in range(3):
        powers.append(mul(powers[-1], x))
    return add(*(scale(power, Q(value)) for power, value in zip(
        powers, [".16", "-2.3", "5.814", "-5.417"]
    )))


def transform(logdev):
    # For polynomial q(y)=sum c_k*y^k, moment sum from log derivative.
    c = polynomial_coeffs()
    return sum(c[k] * (-1)**(k+1) * logdev[k-1] for k in range(1,N+1))


C3 = pad([-9,-2])
C2 = pad([8,-3])
C1 = pad([0,8,2,1])
C0 = pad([0,0,0,-2])
v = pad([Q(8)])
for _ in range(5):
    v2, v3 = mul(v,v), mul(v,mul(v,v))
    F = add(mul(v,v3), mul(C3,v3), mul(C2,v2), mul(C1,v), C0)
    F_v = add(scale(v3,4), scale(mul(C3,v2),3), scale(mul(C2,v),2), C1)
    v = add(v, scale(div(F,F_v),-1))
v2, v3 = mul(v,v), mul(v,mul(v,v))
F_v = add(scale(v3,4), scale(mul(C3,v2),3), scale(mul(C2,v),2), C1)
free_num = add(mul(pad([2,1]), v3), mul(pad([-2,4]), v2),
               mul(pad([0,-6,-2,-1]),v), pad([0,0,0,2]))
leading = div(free_num,F_v)
boundary = div(leading,v)
Q0 = polynomial_coeffs()[0] + transform(logarithm_derivative(v))
Q1 = transform(logarithm_derivative(boundary))
print("limiting log ratio majorant =", float(Q0))
print("boundary correction =", float(Q1))
assert Q0 < Q("-.818")
assert 0 < Q1 < 4

x_radius = Q(1,10)
Q_amplifier = sum(k * abs(c) / x_radius**k for k,c in enumerate(polynomial_coeffs()) )
print("amplifier", float(Q_amplifier))
assert Q_amplifier < 3_000_000_000

# A direct rational interval for ln(x), using 2 atanh((x-1)/(x+1)).
def log_bounds(x, terms=120):
    if x < 1:
        lo, hi = log_bounds(1/x, terms)
        return -hi,-lo
    y = (x-1)/(x+1)
    low = 2*sum(y**(2*k+1)/(2*k+1) for k in range(terms))
    high = low + 2*y**(2*terms+1)/((2*terms+1)*(1-y*y))
    return low,high


# Cubic Hermite interpolation at 1/5 and 9/10 to log(1-x)/2.
h = Q(7,10)
a = Q(1,5)
y0 = tuple(z/2 for z in log_bounds(Q(4,5)))
y1 = tuple(z/2 for z in log_bounds(Q(1,10)))
d0 = -Q(5,8)
d1 = -Q(5)
basis = (
    [1,0,-3,2],
    [0,0,3,-2],
    [0,1,-2,1],
    [0,0,-1,1],
)
x = pad([-a/h,1/h])
powers = [pad([1])]
for _ in range(3):
    powers.append(mul(powers[-1],x))
basis = [add(*(scale(power,b) for power,b in zip(powers,row))) for row in basis]
for k, bound in enumerate([Q(".16"), Q("-2.3"), Q("5.814"), Q("-5.417")]):
    upp = max(basis[0][k] * value for value in y0)
    upp += max(basis[1][k] * value for value in y1)
    upp += basis[2][k] * h * d0 + basis[3][k] * h * d1
    assert upp < bound

# For real roots this log majorant can be integrated against empirical y moments.
# Log errors on |x|=.1. The constants are proved from the transfer bounds in the note.
n = 107
error_log_cap = 1760 * Q(".76") ** n
error_log_free = 16 * Q(5,12) ** n
upper = Q0 + Q1 / n + Q_amplifier * (error_log_cap + error_log_free) / n
assert upper < log_bounds(Q("3.6")/8)[0]
print("all n >= 107 give cap endpoint bound 3.6^n / 4")
