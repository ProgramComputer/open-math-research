"""Independent rational bounds on the numerical margins in both axis estimates."""
from fractions import Fraction as Q
from math import factorial, isqrt

# The decimal constants in the proof are rational. Use outward bounds at
# twelve decimal places for square roots and Taylor bounds elsewhere.
def D(value):
    return Q(str(value))

def down(x):
    x = Q(x) * 10**24
    return Q(isqrt(x.numerator // x.denominator), 10**12)

def up(x):
    return down(x) + Q(1, 10**12)

def alternating(x, start, series, length):
    return sum((-1)**i * x**(2*i+start) / series(2*i+start) for i in range(length))

def sine(x):
    return alternating(x, 1, factorial, 10)

def cosine(x):
    return alternating(x, 0, factorial, 10)

def upper_sine(x):
    return alternating(x, 1, factorial, 11)

def upper_cosine(x):
    return alternating(x, 0, factorial, 11)

def exp_upper(x):
    assert 0 <= x <= 1
    return sum(x**i/factorial(i) for i in range(14)) + 2*x**14/factorial(14)

def atanh_upper(x):
    assert 0 <= x < 1
    return (sum(x**(2*i+1)/(2*i+1) for i in range(64))
            + x**129 / (129*(1-x*x)))

def sq(x):
    return x*x

# Machin's formula and two geometric series remainders.
def atan(x, n):
    return alternating(x, 1, lambda i:i, n)
pi0, pi1 = D(3.14159), D(3.14160)
assert pi0 < 16*atan(Q(1,5),10)-4*atan(Q(1,239),11)
assert pi1 > 16*atan(Q(1,5),11)-4*atan(Q(1,239),10)
log2 = 2*atanh_upper(Q(1,3))
assert log2 < D(.694)

m, n = 256, 512
M = (2*m+1)*(m+1)
lam = n + Q(3,2)
half, mid = Q(1,2), D(.7)
c, s = cosine(half), sine(half)
assert c > D(.877) and s > D(.479)
assert c*down(c) > D(.82) and 2*s > D(.958)

# Horizontal Lemmas 2 and 3. The bound for M_A increases with 1/sqrt(m).
z = M+6
assert z < 2*m*m + Q(7,2)*m and z <= 2*m*m+D(3.04)*m
assert 4*m+1 < 6*(z-1)
I = Q(1,3) + Q(4,9)*log2
assert I+(Q(3,4)+Q(1,4*m))*(1+8*log2)/m < D(.663)
assert 18*Q(M,M-1)*(1+Q(1,M))/(16*(1-Q(6,M))) < 2
assert 3*(1+D(.02)/m)/down(pi0) < D(1.70)
ratio = up(D(1.8)*(1+D(.8)/(m-1)))
assert ratio < D(1.35) and D(3.4)*ratio*up(Q(m,m-1)) < D(4.6)
assert Q(6*n,2*n+1)*Q(M,M-1) < 3
assert D(1.70)/16*(pi1-down(Q(2,64))+D(.8)*(Q(3,16)+pi1/m)) < D(.334)
assert D(.334)+Q(3,n) < D(.340)
assert D(3.4)*D(1.35)*(3+pi1/16) < D(14.7)

# Horizontal Lemmas 4 and 5.
assert up(Q(3,4))*half/c < half
assert (exp_upper(half)+sum((-half)**j/factorial(j) for j in range(15)))/2 < D(1.13)
assert D(1.13)*3*2*atanh_upper((1-c)/(1+c)) < D(.444)
assert 1/c**2 < D(1.3) and sq(upper_sine(half)/(c*half)) < D(1.2)
assert (D(.444)*D(1.3)+D(1.2))/16 < D(.112)
assert up(1+D(.1)/D(1.5)) < D(1.034)
r = down(Q(3,4))
assert D(1.034)*up(D(1.5))+up(2/pi0) < D(2.4)
assert D(1.034)*4/(3*(1+r))+up(2/pi0)*(up(Q(1,8))/(1+r)+1) < D(2.4)

# Horizontal Section 3, including both transition angles.
assert 2*D(7.6)/(n*s) < D(.063)
for tangent, error in [(upper_sine(mid)/cosine(mid),D(.045)),(up(3),D(.118))]:
    v = Q(3,4)*tangent
    assert (D(.4)/D(1.5)+v*exp_upper(v/D(1.5)))*D(17.8)/n < error
a = Q(1,M)
p0 = upper_cosine(half)**3
q0 = 2/pi0 * upper_sine(mid)**3*(Q(1,3)+a)/down(cosine(mid))
assert p0+sq(q0) < D(.83)**2
assert atanh_upper(up(3)/2)-down(3)/2 < D(.46)
p1 = upper_cosine(mid)**3
q1 = 2/pi0*(up(p1)*D(.46)+a/down(half))
assert p1+sq(q1) < D(.71)**2
assert 1-Q(n+3,4*n)/(1+down(1-Q(1,n*n))) > D(.87)
assert (D(.87)-D(.674))*M > up(2*(lam+D(.1))/pi0)
assert lam/(lam+D(.1))-6*a*up(2/pi0) > D(.998)
assert Q(1,8)+Q(3,8)*4/pi0**2 < D(.53)**2 and 2/pi0*a*up(n) < D(.001)
assert Q(3,105)+Q(1,32) < D(.1)
assert up(Q(1,8))*2*D(.674)/(pi0*D(1.5)) < D(.102)
assert D(4.8)*D(1.1)*D(7.6)/n+D(.102) < D(.181)
assert D(.181)*4/3+D(2.4)*3/n+D(.54) < D(.998)

# Horizontal central range. All angles are in radians.
assert 2/pi0*(Q(1,3)+a)/down(c) < D(.24)
assert lam/(lam+D(.1)) > D(.999)
assert D(.999)-D(1.13)*D(.674) > D(.23)*up(1+D(.03)**2)
assert 6*Q(M,M-1)/D(.23) < D(26.1)
assert D(.674)*D(26.1)*Q(M,M-1)/(2*n+1) < D(.018)
assert D(.4)*D(17.8)/n < D(.014)
assert (D(.112)/4+Q(3,8))*D(.674) < D(.272)
assert exp_upper(3*upper_sine(half)/(4*c*lam))-1 < D(.001)
num = D(.03)+D(.674)+D(.018)+D(.272)/4+D(.001)+D(.007)
assert num/(1+D(.23)*D(.82)) < D(.672)
assert down(1-D(.672)**2) > D(.74)
assert (num-D(.674)+D(.375)*D(.334)+D(.125)*D(.340))/D(.74) < D(.4)
assert num/D(1.6) < half
def top_wave(theta, phi):
    return D(.112)*phi**2+Q(3,8)*(up(1+1/(4*theta**2))+1/(2*theta))/theta
assert top_wave(2*pi0/3,D(.01)) < D(.228)
assert (D(.112)*D(.01)**2+Q(3,8))*D(.674) < D(.253)
assert top_wave(D(5.12),half) < D(.112)
T = upper_sine(Q(1,8))/cosine(Q(1,8))
assert up(1+T**2) < D(1.008) and 2*T < D(.252)
assert D(.481)*D(1.008)+D(.014)*D(.252) < D(.49)
assert D(.018)*D(1.008) < D(.019)
assert D(1.75)**2/(8*s) < D(.81)
assert D(1.62)*D(4.6)/n < D(.015)
assert 1/c < D(1.14)
assert D(.57)*half*D(.334)+D(1.14)*(D(.015)+Q(9,4*n)) < D(.12)
assert D(1.14)*D(25.1)/n < D(.057)
assert D(1.5)*(half-Q(1,96))-D(.75)/(32*down(c)) > D(.70)
assert D(.24)*D(.252)/4 < D(.016)
assert (D(.70)-D(.016))*D(.86) > D(.588)
assert D(.82)*D(.86) > D(.70)
assert D(.015)*D(1.008)+D(.49) < D(.506)
assert D(.334)*D(1.008)+D(.014) < D(.352)
print("Horizontal rational margins pass.")

# Vertical bounds on F, the secular ratio and the endpoint range.
assert 1-Q(2,n)*(1+D(1.5)*D(3.04)) > D(.978)
assert 1+Q(6,n+1)+Q(2,n)*D(1.5)*D(3.04) < D(1.03)
assert 1+Q(2*n+7,n-1) < D(3.04)
assert Q(M,M-1)/(1-D(.663)) < 3
assert (m+D(1.5))*(2*m+half) >= z
assert Q(27,4*(2*n+1)) < D(.0066)
assert D(1.25)*D(1.002)*(2*log2+1) < D(2.992)
assert up(8*(lam+D(.1))/(pi0*lam**2)) < D(.072)
assert D(1.072)/s < D(2.24) and 2/down(Q(15,16)) < D(2.24)
assert down(2*lam/pi1) > 18
assert D(.978)-D(1.03)*D(.0066)-(D(2.992)+D(1.25)*D(2.24))/6 > 0

# Central tests in vertical.md and derivative bound in vertical-finite.md.
v = D(.877)
assert D(.978)-D(.337)*D(1.13)/(v*down(v))-D(3.102)/(7*D(.958)*down(v)) > 0
x = D(.014)
v = cosine(x)
assert 7/lam < x
assert (1+D(.444)*x*x)/(v*down(v))-1 < D(.0004)
assert x/sine(x) < D(1.00004)
assert D(1.00004)*(D(.0004)+1-v)+D(.00004) < D(.001)
assert 1-D(.674)*D(1.0004)-D(.0004) > D(.32)
assert sine(D(.008)) > D(.007)
bound = 1-D(.674)*D(.0154)
assert bound/D(1.0004)>D(.988) and bound-D(.0004)>D(.988)
assert cosine(D(2.98)) > -D(.988)
assert 3*(1+1/D(.988)) < D(6.1)
assert (pi1-D(2.98))/D(2.98)+D(.001) < D(.056)
assert D(6.1)*D(.056) < D(.978)
assert exp_upper(half/down(3)) < D(1.34)
assert D(1.34)/(r**2*down(r))*(1+D(1.5)/down(3)/4) < 4
print("Vertical rational margins pass.")
