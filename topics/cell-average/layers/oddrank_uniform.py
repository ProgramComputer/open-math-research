"""Fixed symbolic inequalities for the odd leading forms. Requires SymPy."""
from sympy import symbols, Rational as Q, Poly
x,y=symbols('x y')
def check(mode):
    f=[Q(x,1000) for x in ([0,565,250,120,50,15] if mode==0 else [0,585,93])]
    b=len(f)
    for k,l in [(k,l) for l in range(1,b+1) for k in range(1,l+1)]:
        i=Poly(k+(x if k==b else 0),x,y,domain='QQ')
        j=Poly(l+(y if l==b else 0),x,y,domain='QQ')
        m=i+j
        C=lambda i:i*(2*i+1)
        B=lambda i:(i+1)*(2*i+1)
        M=C(m);N=B(m-1);a=Q(5,2);u=M+a
        def I(i,j):
            return ((4*i-1)*u*B(j),(u-C(i))*(u-C(i-1))*(M-B(j)))
        def W(i,j):
            return (2*u*i*(4*j+1),(u-N)*(u-C(i))*(M-B(j)))
        def H(i,j):
            return (a*i*(4*j+1)*(M-1),m*(u-C(i))*(M-B(j)))
        L=(Q(50,157)*(2*m+Q(17,64)),(2*i+Q(1,4))*(2*j+Q(1,4)))
        T=(u*(2*m-1),(u-N)*(u-C(m-1))*(M-1)*(m-1))
        def plus(A,B,c=1):
            a,b=A;l,r=B
            return (a*r+c*b*l,b*r)
        bound=(2*((1+(f[k] if k<b else 0)+(f[l] if l<b else 0))*(m-1)-(2*sum(f[:k+l])-1)),m*(m-1))
        if mode==0:
            d,e=plus(plus(bound,T,-2),plus(I(i,j),I(j,i)),-1)
            t,s=plus(W(i,j),W(j,i),Q(1,4) if k==1 and l>1 else 1)
        else:
            d,e=bound;t,s=plus(H(i,j),H(j,i))
        assert min(d.coeffs())>0 and d.coeff_monomial(1)>0
        p=(d*s)**2*L[1]-(e*t)**2*L[0]
        assert min(p.coeffs())>0 and p.coeff_monomial(1)>0
    print('PASS',b*(b+1)//2,'regions for inequality',mode)
if __name__=='__main__':
    for mode in [0,1]:check(mode)
