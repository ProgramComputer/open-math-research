"""Independent rational checks for the inequalities outside the degree loop."""
from fractions import Fraction as Q
from math import isqrt, factorial

if not __debug__:
    raise RuntimeError("Enable assertions")

UNIT = 1 << 42


def lower(x):
    return Q(isqrt(x * UNIT**2 // 1), UNIT)


def upper(x):
    return lower(x) + Q(1, UNIT)


def partial(x, start, terms):
    # First terms of arctan, sine or cosine are summed elsewhere as needed.
    return sum((-1)**i * x**(start + 2*i) / factorial(start + 2*i)
               for i in range(terms))


def atan_sum(d, terms):
    return sum(Q((-1)**i, (2*i+1)*d**(2*i+1)) for i in range(terms))


# Machin's formula. The two consecutive truncations enclose each arctangent.
pi_lo, pi_hi = Q("3.1415"), Q("3.1416")
assert pi_lo < 16 * atan_sum(5, 8) - 4 * atan_sum(239, 5)
assert pi_hi > 16 * atan_sum(5, 9) - 4 * atan_sum(239, 4)
N = 257
M = N * (N+1) // 2
v = Q(".866")
D = Q("5.74")
a = Q(2, N*N)
ell = 1 + a
assert v*v < Q(3, 4)
assert Q(".6515") < 1 - 2/D
assert Q(1, M-1) < a
assert 1+4/(N*v)**2 < Q("1.001")**2
assert Q(".2")/(N*v) < Q(".001")
assert Q("1.5") * ell * (1+a)/(1-6*a) < Q("1.501")
assert Q("1.501") * N / (4*(2*N-1)) < Q(".189")
assert Q("2.5")*(1-3*a)*v**2 > 1  # Sign of 1-hv^2
assert (N/(Q(2*N-1))) < Q(".501")
assert Q("1.501")*Q("1.5") < Q("2.26")
assert (Q("2.26")*Q(".501")-1)**2/(4*Q("2.26")) < Q(".003")
assert Q(".189")*Q("2.5")*(1+D/N) < Q(".484")
assert 1-Q(".487")*D/N > Q(".987")
assert 1+Q("2.13")*D/N < Q("1.048")
assert Q("1.048")**2 + (Q("3.26")*D/(2*N))**2 < Q("1.05")**2
assert Q("2.5")/(1-6*a) < Q("2.51") < 4
assert D/(2*N-1) < Q(".012")
assert Q(".72")**2*(2*N-1) > N
assert 2/pi_lo < Q(".637") < Q(".8")**2


def tau_sq(x):
    return (2*x+1)/(2*x-1)


assert tau_sq(v*N) < Q("1.003")**2
# For J(1), apply transfer (2) at k = 2 and then contract.
assert 2*(5*v+1)/(5*v-1) < Q("1.84")**2
assert Q("2.26")*D*Q(".8")*Q("1.84")/(N*lower(v)) < Q(".080")
assert Q("1.003")*a*upper(2*N/pi_lo)/(v*lower(v)) < Q(".0005")

# Mixed estimates. Compare d_i and g_i by using k >= 3.
assert Q(".8")**2*(1+2/(49*v*v)) < Q(".84")**2
assert Q("1.5")/N < Q(".006")
assert tau_sq(Q(".4")*N) < Q("1.006")**2
assert tau_sq(Q(".1")*N) < Q("1.021")**2
assert tau_sq(2) < Q("1.3")**2
assert Q(".076") * Q("1.021") < Q(".078")
assert Q(".8")*Q("1.001")*Q("3.26")*D/(2*N*Q(".84")) < Q(".040")
assert Q(".8")*Q("1.048") < Q(".84")
assert 1+D/(2*N-1) < Q("1.012")
assert Q("2.26")*Q("1.012")*Q(".8")/(2*Q(".84")) < Q("1.14")
assert Q("1.4")*Q("1.001") < Q("1.41")

# First exclusion after rescaling by sigma.
c0 = Q("1.001")*D*ell/(N*Q(".1"))
assert Q(".987")*c0 < Q(".223")
assert Q("1.003")*c0/lower(v) < Q(".243")
assert D*ell*Q(".0005") < Q(".003")
assert Q(".080")*Q("1.001")/2 < Q(".041")
assert Q("1.987")-sum(map(Q, (".223",".243",".003",".041",".012"))) > Q("1.46")

# Comparison to the cosine sums.
assert D*ell < Q("5.741")
assert 3*Q("5.741") < Q("17.23")
assert 1-pi_lo/pi_hi < 2*Q(".00002")-Q(".00002")**2
mass = Q(".790")
weight_error = (mass*((D+1)/M + Q(".00002") + Q(".05")/N)
                + Q(".1")*Q(".032") + (Q("17.23")+D)*Q(".00015")
                + 9460*Q(2, 10**9))
assert weight_error < Q(".010")
# In each diagonal the endpoint is the smallest possible radicand.
assert 2*Q("1.6")*(N-Q("1.4"))/(pi_lo*(N+Q(".5"))) > Q(".9")
# The first factor is above .63 and each intermediate result up to
# the last division is above .9. Allow six more roundings.
assert (1+Q(1,630000000))*(1+Q(1,900000000))**6 < 1+Q(1,10**8)
T = Q("2.3")
assert T*T*Q(".4")**2 > 1-Q(".4")**2
# exp(x) <= 1/(1-x) where 0 <= x < 1.
assert (1+Q(".1")/N)/(4*(1-T/(4*N))) < Q(".26")
v_near = lower(1-Q(".1")**2)
assert 1/(1-Q(".05")/v_near) < Q("1.054")
assert Q(".032")*Q(".75")*Q("1.054")/v_near < Q(".026")
assert Q(".810")/v_near < Q(".815")
# Bound exp(T/2) by splitting the exponent into 16 terms.
assert mass + Q(".024")*T/(1-T/32)**16 + Q(".0036") < 1
assert Q("11.4")/160*upper(1+Q(80,128)**2) < Q(".085")
assert 2*upper(2)*4729/(1<<30) < Q(".000013")
assert max(3*(1<<60), 2*(1<<30)*(6*4729)**2, (1<<30)*10**9) < 1<<63

# Phase lower bound. arcsin(w)-w <= w^3/5 follows by differentiation.
dmax = Q("17.23")
tmin = Q(".9994")
assert 1-dmax/M > tmin
assert Q(".36")/lower(1-Q(".36")**2) < Q(".386")
assert Q(".386")*Q("5.741")/tmin < Q("2.218")
assert Q(".386")*(1+Q(".5")/N)/tmin < Q(".387")
w = Q("2.218")/N
lam = N+Q(".5")
y = Q("2.223")
assert w*lam < y
assert (1-w**2)**3*(1+Q(".00006"))**4 > 1
x = Q(".75")*w/(lam*lower(1-w**2))
assert x/(1-x) < Q(".000026")
assert Q(1,2)/lower(1-w*w)**3 < Q(".6")
assert lam*w**3/5 < Q(".000034")
assert Q(".00006")+Q("1.00006")*Q(".000026")+Q(".000034") < Q(".0002")
assert (1+dmax)*Q(".0002") < Q(".004")
u = Q(".85")
assert 1-u*u < Q(".527")**2
assert (1+Q(".1")/lam)*(1+1/(2*u*u*lam**2)) < Q("1.001")**2
assert (Q("1.048")*Q("1.001")/u + Q(".527")*Q("3.26")*D/N)/lower(u) < Q("1.39")
# Even numbers of alternating terms give lower bounds here since
# the remaining terms decrease in magnitude at these arguments.
a0 = Q(".8")
assert tmin*partial(a0, 0, 8)+partial(a0, 1, 8)/a0 > Q("1.59")
assert partial(a0, 1, 8)/Q(".387") > Q("1.85")
assert min(partial(Q(1), 1, 8), partial(y, 1, 8)) > Q(".793")
assert partial(y, 0, 8) > -Q(".608")
assert -Q(".608")+Q(".793")/Q(".387") > Q("1.44")
assert Q("1.44")-Q(".004") > Q("1.39")

# Case limits in the final table.
for rho, rmax in [(Q(".2"), Q(".045")), (Q(".8"), Q(".017"))]:
    d = Q("5.741")*(1+rho)/(2*rho)
    assert d*Q(".55")/(N*tmin*lower(1-Q(".55")**2)) < rmax
for u, bound in [(Q(".4"), Q(".337")), (Q(1), Q(".796"))]:
    assert Q(".765")*(u+Q(".006"))+Q(".026") < bound
print("PASS constants, rounding, phase and case limits")
