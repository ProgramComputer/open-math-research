from sympy import Poly,symbols,Rational
X,Y,U=symbols('x y u')
X,Y,U=[Poly(s,X,Y,U) for s in (X,Y,U)]
def test(v,k,shift=True,r=48):
 m=v+k;n=2*m-1;a=v;b=n-v
 E=31+10*U if shift else 31
 F=10+10*U if shift else 10
 z=m*(2*m+1)*F+E
 H=lambda i:z-(i+1)*(i+2)*F*Rational(1,2)
 H0=H(0);Hn=H(n)
 T=lambda i:(2*i+1)**2*H(i-1)*4
 R=lambda i:(2*i+2)*(4*i+1)*H(i)
 g0=(2*n+1)*H(1)*H(n-1)
 dg=g0-3*n*H0*Hn
 df=(2*a+2)*(2*b+1)*H(a+1)*H(b-1)
 nf=df-(2*a+3)*2*b*H(a)*H(b)
 dv=(2*a+3)*(2*b+2)*H(a)*H(b-2)
 nv=dv-(2*a+4)*(2*b+1)*H(a-1)*H(b-1)
 A=m*4*(n+1)*(64*n+17)*H0*Hn*g0*T(a)*T(b)*nf*dv*50
 B=64*(2*n+1)**2*z*H(n-1)*dg*R(a)*R(b)*df*nv*157
 L=z*z*H(n-1)**2*157*4*(8*v+9)*(4*n-8*v+1)
 M=4*H(2*v)**2*H(n-2*v-2)**2*50*(64*n+81)
 C=10000*L+r*r*M
 D=C-200*r*L
 P=(6*v*k+5*k-5*v)*(m+5)-v*k
 Q=3*v*k*(m+5)
 Z=B*P*C-A*Q*D
 vals=[(s,len(w.terms()),len([a for a in w.coeffs() if a<0]),w.TC()>0) for s,w in (('g',dg),('f',nf),('v',nv),('Z',Z))]
 return Z,vals
if __name__=='__main__':
 for v,k in [(1+X,2+Y),(4+X,4+Y),(8+X,8+Y),(16+X,16+Y)]:
    Z,V=test(v,k,False)
    print(V)
