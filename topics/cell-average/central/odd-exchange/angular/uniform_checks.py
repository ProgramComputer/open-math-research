"""Exact transfer identities and endpoint bounds for uniform.md."""
from fractions import Fraction
from math import factorial, isqrt
from sympy import Matrix, cancel, diag, simplify, sqrt, symbols

def d(x):
    return Fraction(str(x))

def root(x):
    x=Fraction(x)*10**20
    return Fraction(isqrt(x.numerator//x.denominator),10**10)

def upper(x):
    return root(x)+Fraction(1,10**10)

def identities():
    k,t=symbols('k t')
    u=2*t/(1+t**2)
    x=(1-t**2)/(1+t**2)
    q=Matrix([[1-1/k,-x/(2*k*u)],[-x/(2*k*u),1]])
    sigma=sqrt(k/(k-1))
    mat=diag(sigma,1/sigma)*Matrix([[x,-u],[u,x]])
    assert all(simplify(z)==0 for z in mat.T*q*mat-q)
    assert cancel(mat.det()-1)==0
    for sign in (-1,1):
        eigenvalue=1+(sign/u-1)/(2*k)
        assert cancel((q-eigenvalue*diag(1,1)).det())==0
    L,K,h,s=symbols('L K h s')
    p=(2*k-1)/(2*k)
    r=(2*k-2)/(2*k-1)
    lm=(s-p*(1-s))*L+(1+p)*s*K
    km=r*((p*s-(1-s))*K-(1+p)*(1-s)*L)
    y=K/(2*k)
    ym=km/(2*k-2)
    delta=-(1-s)*(4*k-1)*(K+L)/(2*k*(2*k-1))
    assert cancel(ym-y-delta)==0
    assert cancel((h+4*k-1)*ym-lm-(h*y-L)-(h+2*k)*delta)==0
    theta,J,p,S=symbols('theta J p S')
    den=(theta*K-J*L)/(2*k)
    original=den*(h*p+2*k*S)-(theta-h*J/(2*k))*(L*p+K*S)
    assert cancel(original-(theta*p+J*S)*(h*y-L))==0
    print("The normalized quadratic form and both corrected-column identities pass.")

def margins():
    # Machin's identity, a geometric series and a Taylor lower bound.
    def atan(y,n):
        return sum((-1)**i*y**(2*i+1)/(2*i+1) for i in range(n))
    pi=d(3.1416)
    assert 16*atan(d(.2),11)-4*atan(Fraction(1,239),10)<pi
    assert 16*atan(d(.2),10)-4*atan(Fraction(1,239),11)>d(3.1415)
    log_limit=d(11.091)
    assert 32*(sum(Fraction(1,(2*i+1)*3**(2*i+1)) for i in range(12))
               +Fraction(2,25*3**25))<log_limit
    log2=d(.6932)
    assert log_limit/16<log2
    M=4096
    L=12*log2
    for m,n,c in [(512,9,d(.665)), (4096,12,d(.653))]:
        assert (d(.65)+(1+Fraction(1,2*m))*(1+n*log2)/m)/(1-Fraction(1,2*m))<c
    assert d(3.01)*d(6.01)*d(.376)<8 and d(3.01)*d(10.01)*d(.252)<8
    assert d(1.292)**2>Fraction(5,3) and d(1.032)**2>Fraction(33,31)
    assert (1+Fraction(1,4*M)+Fraction(1,32)+Fraction(1,4))/root(d(3.1415))<d(.73)
    assert d(2.34)*d(.69)<d(1.62)
    assert d(1.292)*upper(1+1/(2*d(.69))**2)<d(1.62)
    assert d(1.292)*upper(d(1.125))<d(1.371)
    assert d(2.34)*d(1.371)*upper(d(1.125))<d(3.41)
    def exp_low(x):
        return sum(x**i/factorial(i) for i in range(9))
    assert d(6.82)/exp_low(1-d(1.62)/d(6.82))<d(3.25)
    assert Fraction(1,2)/root(Fraction(63,64))+Fraction(1,128)+2/exp_low(d(1))<d(1.25)
    assert (10*log2+1)*Fraction(1,32)<d(.25)
    # For i<=3, q<=3/4096<1/1024. sqrt(q)*log(1/q) is increasing here.
    assert 10*log2/32<d(.22)
    assert d(3.01)*d(1.125)*d(1.03125)<d(3.5)
    assert d(1.032)*(1+d(1.034))<d(2.1)
    assert 2/root(7)+pi/64<d(.806)
    a=9*log2
    b=a+Fraction(1,7) # log(8/7)<1/7
    a1=4*d(3.25)/root(8)
    a2=d(3.5)*3*d(3.25)*d(.806)
    a3=d(3.8)*2*d(3.25)*upper(8)
    assert d(2.1)*(a1+a2)+a3<138
    b1=4*d(2.34)*a/64
    b2=d(3.5)*d(2.34)*(b**2/2+5*pi/2)/64
    b3=d(3.8)*d(2.34)*8*(1+a)/64
    assert d(2.1)*(b1+b2)+b3<d(17.6)
    c=d(7.6)*d(2.34)*d(1.002)*8*d(3.096)/M+d(2.1)*d(3.5)*d(2.34)*d(1.292)*pi/64
    e=d(2.1)*d(3.5)*d(2.34)*d(1.371)*(3+a)/64
    assert c<d(1.2) and e<d(3.41)
    assert d(.73)*(upper(138*d(17.6))+d(1.2)*4+d(3.41))<43
    for r in [16,512]:
        assert d(.73)*(138/root(r)+d(1.2)*upper(r)+d(3.41))<43
    print('The transfer and summation margins pass.')
    assert pi+d(1.251)*(3+pi/64)/64<d(3.21)
    assert d(3.01)*d(1.25)*3*d(3.21)<d(36.3)
    q=d(.00404)
    assert d(.73)*upper(512)/M<q
    # Whenever u and v occur separately, apply u <= u/v <=1/8,
    # eta*u/v <= q, and 1/(m*v)<=1/M.
    delta0=8*upper(2)*(3+L)/64**3
    assert delta0<d(.001)
    delta=delta0+8*upper(2)*d(1.25)*5/8+d(8.01)*(1+d(1.25)*upper(2)*3/8)
    assert delta<d(22.3)
    assert d(3.8)*d(2.34)*d(.73)*upper(3)*(2+(3+L)/M)<24
    # log(3)<1.1 from the positive Taylor polynomial for the exponential.
    assert exp_low(d(1.1))>3
    assert d(3.8)*(d(.73)/root(3)*d(3.25)*d(4.1)+d(2.34)*q*(3+L))<24
    assert 24*d(22.3)/64<d(8.37)
    t1=8*upper(2)*d(3.25)*d(3.8)/M*(Fraction(5,64)+5*(3+L)/8)
    t1+=d(8.01)*upper(2)*d(7.6)/64*q*(d(3.51)+d(1.25)*(3+L)*d(3.25)*3)
    assert t1<d(1.1)
    t2=d(11.4)*d(4.45)/64*(d(3.25)*(d(.001)+8*upper(2)*d(1.25)*5*q)
               +d(8.01)*q*(d(3.51)+d(1.25)*upper(2)*d(3.25)*3))
    assert t2<d(1.3)
    t3=8*upper(2)*d(3.25)*d(11.4)/64*(d(2.13)*5/64+d(5.57)*5*q)
    t3+=d(8.01)*upper(2)*d(11.4)/64*q*(d(3.51)*(1+L)+d(5.57)*d(3.25)*3)
    assert t3<d(2.6)
    assert 43+d(.4)+d(22.3)/64+Fraction(46,64)+d(36.3)/8+14<64
    pi0=d(3.1415)
    assert d(1.001)/d(.335)<d(3.01)
    assert d(.999)-d(14.3)/root(pi0*512)>d(.64)
    assert d(3.01)*d(.381)*d(14.3)/root(pi0*512)<d(.85)
    assert d(.999)-d(16.49)/root(pi0*512)>d(.58)
    assert 2*d(14.3)*(d(13.10)+d(1.16))/(pi0*512)<d(.255)
    assert d(.64)*d(.58)>d(.255)+d(.02)+d(.012)
    print('The remaining mixed and central bounds pass.')

if __name__=='__main__':
    identities()
    margins()
