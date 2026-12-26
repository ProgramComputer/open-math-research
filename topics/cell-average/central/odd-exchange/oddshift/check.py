"""Upper majorants in the odd comparison. Run with Python 3, assertions on."""
from fractions import Fraction as Q
from math import isqrt, factorial

def d(x):
    return Q(str(x))


def up(x):
    units = 10**9
    return Q(1+isqrt(int(x*units**2)), units)


pi = d(3.142)
N = 2**28
e = Q(1, N)
L = 28*d(.694)
P = 1+L


def angular():
    assert 8193**2*e < d(.251)
    assert 513**2*e < d(.001)
    theta = 8193*e
    assert 8193*(1-theta**2/6) > 8192
    assert 1025*(1-theta**2/6) > 1024
    assert 1/(1-theta**2/6) < 1+d(.043)*e
    assert 1/(1-theta**2/2) < 1+d(.127)*e
    assert 1+Q(1,12)+d(.501)*theta*P < d(1.1)
    assert up(theta) < d(.0056)
    assert d(.501)*theta*P*up(8193) < d(.030)
    assert d(.68) > Q(1,2)+theta/8+Q(1,6)+d(.501)*theta*P
    assert d(.251)*4 < 2
    assert 3*8193*d(2.24)*e < d(.001)
    assert 1+e+d(.127)*e*(1+e)+d(.001)*e < 1+d(1.14)*e
    assert d(1.2)+d(2.28)*d(1.01)+d(1.1)*d(1.42) < d(5.5)
    # Scalar and lower-angle estimates.
    lam = Q(2,3)-Q(4,9)*d(.694)
    assert lam > d(.358)
    assert lam-(14+6*L)*e > d(.357)
    assert 6*e/d(.357)+14/d(.357)**2 < 150 and 6/d(.357)**2 < 60
    assert 3*(2*14+8*e) < 100 and 3*12 < 40
    err = (100+40*L)*e
    assert 3*(1+2*e**2)/(1-err) < d(3.01)
    assert (1+d(3.01)*e)/((1-err)*(1-d(3.01)*e)*(1-e))-1 < (120+45*L)*e
    assert 16*d(1.01)**2*2 < 34
    assert 68*e+4*(105+40*L)*e < d(.001)
    assert 1-(1+e)/4 > d(.749)
    assert 1-d(1.95)**2*(1+e)/4 > 0
    assert up((1+theta**2)/2) < d(.708)
    assert 2*d(.708)/d(1.949) < d(.73)


def mixed():
    assert d(5.5)+3*d(1.01)+2*d(1.42) < 12
    assert 2*d(5.5)+d(.4)*d(1.01) < 12
    assert (18+6)*d(1.42)+2*(d(5.5)+d(3.1)*d(1.42)) < 60
    assert (d(2.5)+Q(2,3))*d(1.42)*up(Q(1,3)) < d(2.6)
    assert 47+d(1.83)*33+d(2.24) < 110
    assert d(2.51)*(d(1.1)*8194+d(1.5)*d(2.24))*d(2.6)*pi < 190000
    for mr, mc in [(d(2.24), 1), (1,d(2.24))]:
        assert d(2.6)*pi*mr+6*mc < 25
    const = (190000+d(2.51)*33*25+d(2.51)*d(2.02)*66
             +d(2.51)*5*d(1.41)*66+110*(20+4+2)
             +8194*d(2.6)*pi+47*4+d(2.21)*66)
    linear = (d(2.51)*33*84+d(2.51)*d(2.02)*(33+d(4.48))
              +d(2.51)*(5*d(1.41)*33+10*d(2.24))
              +110*(6+1+3)+47*4+d(2.21)*33+6*d(2.24))
    assert const < 400000 and linear < 18000 and 2*110 < 300
    err = (300*L**2+18000*L+400000)*e
    cost = 3*err+78*(120+45*L)*e+25*(150+60*L)*e
    assert cost < d(.02)
    print("Mixed cost", float(cost))


def remaining():
    assert 8193**3 < 750000**2 and 1025**3 < 33000**2
    U,V = 750000,33000
    assert d(1.01)*d(2.24)*2 < 5
    assert d(1.17)*d(1.42)*up(3) < 3
    assert d(1.83)*d(1.42)+d(2.01)*d(1.01) < 5
    assert d(1.35)**3*d(1.5)/4 < d(.97)**2
    assert d(.97)**2*d(1.5)/(1-d(.043)*e)**3 < d(1.2)**2
    assert d(2.4)*1025*d(1.01)**2*3*d(2.24) < 17000
    assert 16*P*e < 1
    D1 = 16*V*P**2+(53+22*P)*N
    D2 = 16*V*P**3+(18*P+18)*N
    cost = (d(1.001)*5*D1*e**2
            + d(1.001)**2*d(2.24)*5*(24*pi+24)*D1*e**2
            + d(1.001)**2*e**2*(1500*D2+25*230*P*(16*U*P**2+9*N))
            + 17000*e)
    assert cost < d(.021)
    print("Remainder cost", float(cost))


def exterior():
    # The Taylor partial sums are lower bounds on the exponential.
    for exponent, y in ((d(.6932),2), (d(6.241),513), (d(7.63),2052)):
        assert sum(exponent**k/factorial(k) for k in range(45)) > y
    def tau(p):
        return up(Q(2*p+1,2*p-1))
    def mu(p):
        return up(1+Q(4,p**2))
    assert tau(513)*mu(513) < d(1.003)
    assert (2*up(2)+2*tau(2)+Q(8,3))*d(.8)*tau(2) < d(8.6)
    assert up(8)-1 < d(3.66)/2
    assert d(3.66)*(1+d(.6932))/2 < d(3.1)
    assert d(3.66)*up(2) < d(5.2)
    assert Q(513,512) < d(1.004)
    F = d(6.241)
    for p,r,cap in [(1,2,.23),(2,4,.22),(4,8,.20),(8,16,.16),
                    (16,64,.16),(64,128,.17),(128,513,.31)]:
        t=tau(p)
        eta=min(1,d(.8)*t*up(Q(1,p)))
        f=d(.8)*t
        g=f*up(r)
        u=eta*(t*(2*up(513)+d(5.2))+4*(F+d(1.83))/p)
        v=eta*(3*t*up(513)+Q(8,p))
        if p<128:
            u=min(u,g*(F**2/2+d(3.1)))
            v=min(v,g*(2*F+1))
        u4=pi*g+d(1.83)*f*d(7.63)
        cost = (d(1.003)*(d(8.6)+u+d(1.004)*v+u4)
                + mu(p)*(d(.91)*pi*t*r*up(Q(1,513))+d(4.64)))/513
        assert cost < d(cap)
        print("Column from", p, "exterior bound", float(cost))
    assert 1-d(.32)/d(.358)-d(.041)>0


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    angular()
    mixed()
    remaining()
    exterior()
