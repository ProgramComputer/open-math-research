"""Worst-endpoint arithmetic for the lower radius and the four leading costs."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")


def sqrt_upper(x):
    return F(1 + isqrt(F(x) * 2**80 // 1), 2**40)


def tau(x):
    return sqrt_upper(1 + F(2, 2*x-1))


N = 257
M = N*(N+1)//2
R = 220
a = F(2, N*N)
ell = 1+a
D = F("5.74")
h = F(5, 2)
bend = F("1.501")
# a also majorizes b. The scalar bound on the bend holds at this cutoff.
assert F(3, 2)*ell**2/(1-6*a) < bend
assert bend*N/(4*(2*N-1)) < F(".189")
e = F(".189") * D/N
assert F(".3485")/ell > F(".3484")
assert 2/F(".3485") < D
assert ell * sqrt_upper(3) < F("1.8")
assert ell * N * 10 < M
assert 1 + F(3, 2)*bend < F("3.26")
assert F("3.26")*D < 19
# The cited phase estimate uses a nonpositive 1-hv^2. Check both signs.
assert F(N,2*N-1) < F(".501")
assert F(3,2)*bend*F(".501") < F("1.13")
assert 1+F("2.13")*D/N < F("1.048")
assert bend/2 < 1
assert (F("2.26")*F(".501")-1)**2/(4*F("2.26")) < F(".003")
assert 1-e*h*(1+D/N)-F(".003")*D/N > F(".987")
assert F("1.048")**2 + F(19, 2*N)**2 < F("1.05")**2
assert F(19, 2*N) / F(".987") < F(".05")

# At radius at most one, the square root in the denominator exceeds .999.
assert 1-(1+F(1,N))/(2*F("1.999")) > F(".74")
assert 1-F(1,N*N) > F(".999")**2
assert F(19, M) < F(".001")
assert F(".987")*F(".74")-F(".001") > F(".729")
assert F("1.82")*sqrt_upper(F(1,8)) < F(".644")
assert F("1.048")*F(".644")+F(".001") < F(".677")
assert F(".8")*sqrt_upper(F(1,2))/F(".9") < F(".63")
assert F("1.6")*sqrt_upper(1/(F(".43")*N)) < F(".16")
assert F(".644")+F(".63")*D/M < F(".65")

# Costs in the second order.
assert sqrt_upper(F("3.142")/2) < F("1.254")
assert 6*F("1.254")/F("3.1415")+a*sqrt_upper(N) < F("2.5")
assert sqrt_upper(F(10,3)) < F("1.83")
assert ell*F("1.6")*tau(R) < F("1.61")
assert F("1.61")*F("2.5") < F("4.04")
assert F(N,2*N-1) < F(".51")
assert F(".8")*F("1.5")*bend*F("1.83") < F("3.33")
loss2 = F("7.88")/R

# In the first order, use the two endpoints of the affine bound on A.
assert (1+a)*(h/(1-6*a)-1) < bend
assert (1+a)*F(3,8) < F(".376")
assert 1 + F(7,8)*bend < F("2.32")
assert 1-e*h-bend > -1
assert F("1.048")*ell*N/(2*N-1) < F(".53")
assert ell*F("1.6")*tau(F(N,2)) < F("1.62")
assert ell*F("1.6")*sqrt_upper(F(1,3))*tau(16) < F(".97")
losses = [loss2]
for beta, coeff, mf, c, d, S in [
        ("1.62", "1.39", "2.32", "4.8", "5.5", F(N,2)),
        (".97", "1", "1", "3.1", "2.4", 16)]:
    assert 2*F(beta)*F("1.254")+F(".53") < F(c)
    assert F(".8")*(F(beta)*F(coeff)+F(mf)*F("1.83")) < F(d)
    losses.append(F(c)/R+F(d)*sqrt_upper(F(1,R*S)))

# Cancellation when S < 16.
v = F(1,16)
assert (1-v*v)*F("1.003")**2 > 1
assert F("1.003")*ell < F("1.004")
assert (1+bend)*2 < 6
assert 2*ell+1+e*h+bend*(1+h/3) < 6
assert F("1.003")*(v+F("1.254")*132/N**2) < F(".066")
losses.append(F("1.004")*2*v*v*F("1.254")*sqrt_upper(F(1,N))
              + F(".8")*sqrt_upper(F(1,R))*(F("1.003")*(6*v*v+3*a)+F(".066"))
              + F(".53")/N)
assert losses[-1] < F(".009")
assert max(losses) < F(".056")
assert F(".3484")-F(3,N)-F(".056") > F(".280")
assert F(".3484")-F(3,1025)-F(".056") > F(".289")
print("PASS. Four cost bounds rounded up to millionths",
      [(x*10**6 // 1)+1 for x in losses])
