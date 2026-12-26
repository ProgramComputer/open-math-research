"""Independent rational bounds for the even localization argument.

Run with Python 3.10 or newer and assertions enabled. All tests use integers
and fractions. The only decimal output is rounded *up* to six places.
"""
from fractions import Fraction as F
from math import factorial, isqrt


def upper_root(x):
    """An upper enclosure for the nonnegative square root."""
    x = F(x)
    scale = 10**12
    return F(1 + isqrt((x.numerator * scale**2) // x.denominator), scale)


def report(name, value, target):
    assert 0 < value < F(target)
    digits = -((-value.numerator * 10**6) // value.denominator)
    print(f"{name} <= {digits // 10**6}.{digits % 10**6:06d} < {target}")


def exp_lower(x):
    return sum(x**k / factorial(k) for k in range(7))


if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Archimedean bounds 3.14 < pi < 22/7. Check log 2 by a positive Taylor sum.
pi_low, pi_high = F('3.14'), F(22, 7)
log_two = F('.694')
assert exp_lower(log_two) > 2
N = R = 2**24
m = F(N - 1, 2)
m_min = 2**23
sqrt_N = 2**12
log_R = 24 * log_two

# Transfer (3): maximum of (1 + 4 y / 3) exp(-y/2) at y = 5/4.
assert F(8, 3) < F('1.44') * exp_lower(F(5, 8))
assert 3 * F('1.44')**2 < F('2.5')**2
# Partial sums after summation by parts, using sqrt(b+1) <= sqrt(b)+1/2.
assert F('2.5') * upper_root(F(1, 2)) * (F(12, 7) + F('1.5')) < 6
assert F('2.5') * upper_root(F(1, 2)) * F('3.04') < 6
assert 6 / pi_low < F('1.4')**2

# Projection. Bounds are in terms of 1/N and are largest at the lower cutoff.
ab = F(2, N**2)
ezk_per_delta = F('1.5') * (1 + ab) / ((1 - ab) * (1 - 6*ab))
assert ezk_per_delta < F('1.501')
assert 6 * ezk_per_delta / (4 * (2 - F(1, N))) < 2  # N e
assert 6 + F('1.5') * 6 * ezk_per_delta < 21         # |M_f|
assert 5 + 6 + F('1.5') * 6 * ezk_per_delta < 30    # N |X-1|
assert F('1.5') * ezk_per_delta * (1 + F(6, 2*N-1)) < F('2.26')
assert 1 + F(4, R**2) < F('1.001')**2
factor = 1 + F(30 + 21, N)
assert factor < F('1.001')
assert F('1.4') * factor < F('1.41')
assert 2 / pi_low * F(201, 199) * factor**2 < F('.81')**2
assert F(4, 3) < F('1.16')**2

# Leading terms. The secular bound at z = C_m + 5.6 uses m >= 2^23.
secular = (2 / F('5.6') + F(1, 3) + F(4, 9) * log_two
           + (F(3, 4) + F(1, 4*m_min)) * (1 + 23 * log_two) / m_min)
report("Secular upper bound", secular, "1")
assert F('5.6') / (1 - ab) < F('5.600001')
assert F('5.6') / (2 - F(1, N)) < 3
assert F('5.6') * ezk_per_delta < 9
assert F('2.5') / (1 - 6*ab) < 4
assert (1 + ab) * (F('2.5') / (1 - 6*ab) - 1) < 2
assert 2 / pi_low < F('.8')**2
assert F('13.5') * F('.8') < 11
vmin = F('.86')
assert vmin**2 < F(3, 4)
delta_wave = F('1.000001')
assert 1 + 2 / (2*N*vmin - 1) < delta_wave**2
assert 2 * F('.8') * delta_wave < 3 * vmin**2
assert 1 - F(135, R) - F(3, N*sqrt_N) > F('.99999')
assert 1 - F(30, N) > F('.99999')

# Phase at common nodes. Bound the divided right side in (5) of heads.
y, near = F('2.38'), F('.99999')
assert y == F('.425') * F('5.6')
assert 1 - (y/N)**2 > near**2 and 1 - 8*ab > near
assert F(3, N) * (6 + F('1.4') * sqrt_N * upper_root(8)) + F(27, 4) < 8
assert F('1.4')**2 * 3 < F('2.5')**2 * near**3
assert F('1.26') * F('5.6') * F('2.5') * F('4.2') * pi_high < 233
assert 2*N / pi_high > 3200**2 and F(233+8, 3200) < F('.08')
w = y / N
assert N*w**3 + (w + w**3)/2 < F('1e-7')
# (1-w^2)^(-3/4) <= 1/(1-w^2) and exp(a) <= 1/(1-a) for 0 <= a < 1.
a = 3*w / (4*N*near)
assert w**2 / (1 - w**2) < F('1e-12') and a / (1 - a) < F('1e-12')
assert F('1e-7') + F('1e-12') + (1+F('1e-12')) * F('1e-12') < F('1e-6')
assert F('.08') + 10*F('1e-6') < F('.081')
cos_low = sum((-1)**k * y**(2*k) / factorial(2*k) for k in range(6))
sin_low = sum((-1)**k * y**(2*k+1) / factorial(2*k+1) for k in range(6))
assert cos_low > F('-.724') and sin_low > F('.690')
assert 2*F('-.724') + F('.690')/F('.425') > F('.17')

# Horizontal and upper bands.
assert delta_wave * F('5.600001') * 400 / (N*vmin) < F('.001')
assert delta_wave**4 < F('1.0001')**4 * F('.9999')**3
assert F('1.0001') * max(upper_root(F(1, 2)), F('5.600001')/8) < F('.71')
x = F('.424')
assert near * F('.425') > x and F('5.6') * delta_wave > F('5.600001')
assert F('1.0001')**2 > F('.77')**2 * (1 + x*x)**3
assert 3*x*x < F('.54')
H = F('1.0001') * upper_root(1 / (1 + x*x)) - near*x*x / (1 + x*x)
report("H*(0.424)", H, "0.769")
assert near - delta_wave * F('.769') > F('.23')
assert upper_root(18/pi_low) + ab * sqrt_N < F('2.5')
assert F('5.600001') * 8 * F('2.5') / sqrt_N < F('.028')
assert F('.8') * 21 * 4 / sqrt_N < F('.017')
assert F('5.600001') * (F(24, sqrt_N) + 4 * F('4.004')/(2*N-1)) < F('.034')
assert 1 - F('.028') - F('.017') - F('.034') > F('.90')

# Mixed terms. Rational upper bounds on all critical coefficients.
z_scale = F(1, 2) + F(1, 2*N) + F(6, N**2)
assert z_scale < F('.500001')
assert 5*z_scale / 2 < F('1.26') and 6*5*z_scale / 2 < F('7.51')
assert F('7.51') * F('1.001') < F('7.52')
assert F(7, 6) < F('1.17')
# For j >= m/2 use N/j <= 2N/m and 1 + 1/(4j-2) <= 1 + 1/(2m-2).
assert 2*N/m * (1 + 1/(2*m-2)) < F('4.1')
assert F('7.1') * F('.7') < 5 and F('2.5') + 1/F('.7') < 5
assert F('1.4') * N/m < F('2.81')
assert F('2.81') * (F(3,N) + F('1.17')) < 5  # 2/e < 1
assert F('1.4')**2 * 3 < F('2.43')**2
assert 18**3 * (F('2.43')/6)**2 < 11**3  # integral of the min
assert 5*upper_root(N/m) < F('7.1') and 10*upper_root(N/m) < 21
S = R//8
assert S > 100 and N < S*m/2  # here S and N are cutoff values
sum2 = F('7.52')*(F('2.43')*F('2.5')*pi_high*upper_root(F(1,2))
                  * (F('1.16')*R+2)/(R*sqrt_N) + F(44,R))
large = (F('7.52')*F('.81')*upper_root(F(1,S))
         * (15*pi_high*upper_root(F(1,2))
            + upper_root(F(6,R)) * (F('7.1')*(2+21*log_two)+21)))
report("Ordinary derivative sum", sum2, "0.038")
report("Large column sum", large, "0.15")

# Small column. k >= N/R and k-1 < N/R, l = m-k > .499 N.
assert m/N - F(1,R) - F(1,N) > F('.499')
assert F('7.51') / F('.499') < 16 and 16 * F('1.001') < 17
assert 6 * F('1.001') < F('6.01') and F('6.01') * F('7.51') < 48
assert 4*upper_root(N/(2*m)) < F('4.1') and 2*N/m < F('2.01')**2
assert 2**2*(2*N/m)**3 < F('16.1')**2
assert F('16.1')*5*upper_root(F(1,2)) < 57
assert 17*5*upper_root(2) < 121
assert 48*5*upper_root(1 / (2*F('.499'))) < 241
assert F('7.1') * F('4.1') < 30 and F('2.01')*5*upper_root(2) < F('14.22')
assert F(3,N) < F('.01') and 48*upper_root(1 / F('.499')) < 80
L = F('2.01')*log_R + F('4.1')
medium = (F('.081') * (F(362,sqrt_N) + F(48,R)*(87+F('14.22')*sqrt_N))
          + F(48,R)*F('.81')*F('56.8')
          + 48*F('.81')*F('1.17')*L*upper_root(F(1,8*R)))
small = (F('14.1')/R*(17*F('1.18')*(1+log_R) + 80*F('1.18')*log_R
                       + 48*L*(F('1.18')*log_R + F('1.17')))
         + F(48,R)*(F('56.8')*F('1.41') + 57*F('1.001')))
report("Column sum for 100 <= S < R/8", medium, "0.18")
report("Column sum for S < 100", small, "0.034")
assert F('.18') + F('.038') < F('.22') < F('.23')
print("PASS")
