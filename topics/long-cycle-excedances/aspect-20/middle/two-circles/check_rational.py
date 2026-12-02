"""Exact rational certificate for the two-circle original-row amplitude."""
from bisect import bisect_left
from fractions import Fraction
from math import factorial, isqrt

S = 1 << 64
PI_LO = Fraction(314159, 100000)
PI_HI = Fraction(314160, 100000)
DEGREE = 498
# Heights are one half of these consecutive endpoint integers.
HEIGHT_ENDPOINTS = (
    0, 4, 9, 19, 39, 58, 78, 97, 117, 127, 137, 147, 157, 166, 176,
    181, 186, 191, 196, 201, 206, 211, 216, 221, 226, 231, 236, 240,
    245, 250, 255, 260, 265, 267, 270, 272, 275, 277, 280, 282, 285,
    287, 290, 292, 295, 300, 305, 310, 315, 319, 324, 329, 334, 339,
    344, 349, 354, 358, 363, 368, 373, 378, 383, 388, 393, 397, 402,
    407, 412, 417, 422, 427, 432, 437, 442, 447, 452, 457, 462, 467,
    472, 476, 481, 486, 491, 496, 501, 506, 511, 516, 521, 526, 531,
    536, 541, 546, 551, 560, 570, 580, 590, 600, 610, 620, 630,
)

def ceil_div(a, b):
    assert a >= 0 and b > 0
    return (a+b-1)//b

def up(x, scale=S):
    return ceil_div(x.numerator*scale, x.denominator)

def sqrt_up(x):
    a=x.numerator*S*S
    b=x.denominator
    t=isqrt(a//b)
    return t + (t*t*b!=a)

def exp_lower(x):
    return sum(x**j/factorial(j) for j in range(13))

MANTISSA_BITS = 64

def round_ratio(numerator, denominator, exponent=0):
    if numerator==0:
        return (0, 0)
    shift=MANTISSA_BITS - (numerator.bit_length()-denominator.bit_length())
    if shift>=0:
        return (ceil_div(numerator<<shift, denominator), exponent-shift)
    return (ceil_div(numerator, denominator<<(-shift)), exponent-shift)

def dyadic(x):
    return round_ratio(x.numerator, x.denominator)

def mul_up(x, y):
    return round_ratio(x[0]*y[0], 1, x[1]+y[1])

def mul_ratio(x, n, d):
    return round_ratio(x[0]*n, d, x[1])

def fixed_up(x):
    shift=x[1]+64
    return x[0]<<shift if shift>=0 else ceil_div(x[0], 1<<(-shift))

def pow_up(x, n):
    result=(1, 0)
    while n:
        if n&1:
            result=mul_up(result, x)
        n//=2
        if n:
            x=mul_up(x, x)
    return result

HALF_NEG_UP=dyadic(1/exp_lower(Fraction(1, 2)))
QUARTER_NEG_UP=dyadic(1/exp_lower(Fraction(1, 4)))
LOG_TICK=exp_lower(Fraction(1, 8))
LOG_PREFIX=[LOG_TICK**j for j in range(300)]

def heights(a, b, trace=None):
    """Input endpoints a/2,b/2. Return upper radius and 64-bit dyadic majorants."""
    assert 0<=a<b
    v2=Fraction(b*b, 4)
    r=sqrt_up(v2+PI_HI**2)
    pi2=PI_LO**2
    rho=[sqrt_up((v2+pi2)/(v2+p*p*pi2)) for p in range(1, 32, 2)]
    values=[ceil_div(w*w, S) for w in rho]
    tail=up((1+v2/pi2)/62)
    power=S
    em=pow_up(HALF_NEG_UP, a)
    em_fixed=fixed_up(em)
    costs=[0, ceil_div(r*em_fixed, S+em_fixed)]
    poisson = []
    last = 0
    half_power = (0, 0)
    if a>=4:
        freq=ceil_div(4*DEGREE+40, a)+2
        step=[j*r for j in range(1, freq+2)]
        ex=[em]
        for _ in range(freq):
            ex.append(mul_up(ex[-1], em))
        poisson=[mul_ratio(x, r, S) for x in ex]
        half_power = pow_up(QUARTER_NEG_UP, a)
        emhalf = fixed_up(half_power)
        last=ceil_div(S*S, S-emhalf)
    else:
        freq=0
    if trace is not None:
        trace["parameters"] = (r, rho, tail, rho[-1], last)
        trace["exponentials"] = (em, half_power)
        trace["states"] = {}
        trace["last_poisson_degree"] = 1
    for degree in range(2, DEGREE+1):
        if trace is not None:
            trace["states"][degree] = (values, power, poisson)
        lattice=ceil_div(2*(sum(values)+ceil_div(tail*power, S)), degree)
        if freq:
            den=degree*S
            poisson=[mul_ratio(value, ratio, den) for value, ratio in zip(poisson, step)]
            freq_bound=sum(fixed_up(x) for x in poisson[:-1])+ceil_div(fixed_up(poisson[-1])*last, S)
            if trace is not None and freq_bound < lattice:
                trace["last_poisson_degree"] = degree
            lattice=min(lattice, freq_bound)
        costs.append(lattice)
        values=[ceil_div(value*q, S) for value, q in zip(values, rho)]
        power=ceil_div(power*rho[-1], S)
    if trace is not None:
        trace["states"][DEGREE + 1] = (values, power, poisson)
    return Fraction(r, S), costs

def groups(first=8, last=499, divisor=12):
    result=[]
    k=first
    while k<=last:
        stop=min(last, k+max(0, k//divisor-1))
        factors=[]
        t=S
        for _ in range(1, stop):
            t=ceil_div(t*(k+3), k)
            factors.append(t+S)
        result.append((k, stop, factors))
        k=stop+1
    return result

def lower_log(gain, k):
    return gain / (k + gain / 2)

def isolated_box(last_height, first_cutoff):
    pi_squared = PI_LO**2
    height_squared = Fraction(last_height**2, 4)
    return 1 + 8 * pi_squared / (height_squared + pi_squared) > (
        1 + Fraction(4, first_cutoff)
    )**2


def prefactor_tick(radius, last_cutoff, isolated, divisor=1):
    linear = 2 if isolated else Fraction(200, 3)
    prefix = max(4 * radius**2 / PI_LO, linear * last_cutoff * radius / PI_LO)
    if not isolated:
        prefix = max(prefix, 2 * radius**3 / PI_LO**3)
    tick = bisect_left(LOG_PREFIX, prefix / divisor)
    assert tick < len(LOG_PREFIX)
    return tick


def test(a, b, group_list, size_floor=1000, aspect=20, prefactor_divisor=1):
    r, c=heights(a, b)
    low=max(Fraction(size_floor), 1+Fraction(a*a, 4)/PI_HI**2)
    outcomes=[]
    for k, z, factors in group_list:
        isolated = isolated_box(b, k)
        gain=Fraction(3) if isolated else Fraction(14, 5)
        tick = prefactor_tick(r, z, isolated, prefactor_divisor)
        amplitude=Fraction(sum(x*y for x, y in zip(c[1:z], factors)), S*S)
        penalty=max(low*lower_log(gain, z), aspect*k*lower_log(gain, k))
        logerr=Fraction(tick, 8)+amplitude-penalty
        outcomes.append((logerr, k, z, isolated))
    return outcomes

def audit():
    group_list = groups()
    assert len(group_list) == 57
    assert group_list[0][0] == 8 and group_list[-1][1] == 499
    assert all(left[1] + 1 == right[0] for left, right in zip(group_list, group_list[1:]))
    assert HEIGHT_ENDPOINTS[0] == 0 and HEIGHT_ENDPOINTS[-1] == 630
    largest = None
    counts = {"isolated": 0, "two candidates": 0}
    for lower, upper in zip(HEIGHT_ENDPOINTS, HEIGHT_ENDPOINTS[1:]):
        assert lower < upper
        for bound, first, last, isolated in test(lower, upper, group_list):
            if not bound < -5:
                raise ArithmeticError((lower, upper, first, last, isolated, bound))
            variant = "isolated" if isolated else "two candidates"
            counts[variant] += 1
            if largest is None or largest[0] < bound:
                largest = (bound, lower, upper, first, last, variant)
    assert sum(counts.values()) == 5928
    print("Accepted rational boxes:", counts)
    print("Largest diagnostic log bound:", float(largest[0]), largest[1:])


if __name__ == "__main__":
    audit()
