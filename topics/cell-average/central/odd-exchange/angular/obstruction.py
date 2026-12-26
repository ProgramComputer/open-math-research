"""Exact negative value of exchange.md (10) at m=4096, t=3/4."""
SCALE=1<<128

class Band:
    def __init__(self,l,h=None):
        if h is None:
            l=l*SCALE
            h=l
        assert type(l) is int and type(h) is int and l<=h
        self.lo,self.hi=l,h
    def __add__(x,y):
        if type(y) is int: y=Band(y)
        return Band(x.lo+y.lo,x.hi+y.hi)
    __radd__=__add__
    def __neg__(x): return Band(-x.hi,-x.lo)
    def __sub__(x,y): return x+-y
    def __rsub__(x,y): return -x+y
    def __mul__(x,y):
        if type(y) is int: y=Band(y)
        vals=(x.lo*y.lo,x.hi*y.lo,x.lo*y.hi,x.hi*y.hi)
        return Band(min(vals)//SCALE,-(-max(vals)//SCALE))
    __rmul__=__mul__
    def __truediv__(x,y):
        if type(y) is int: y=Band(y)
        assert y.lo>0
        return Band(x.lo*SCALE//(y.hi if x.lo>=0 else y.lo),-((-x.hi)*SCALE//(y.lo if x.hi>=0 else y.hi)))
    def __rtruediv__(x,y): return Band(y)/x
    def __repr__(x): return '[%d,%d]/%d'%(x.lo,x.hi,SCALE)

m=4096
t=Band(3)/4
C=lambda i:i*(2*i+1)
B=lambda i:(i+1)*(2*i+1)
M=C(m)
N=B(m-1)
w=lambda i:4*i+1

def level(h):
    z=M+t*h
    val=M/(h*(z-t))-1
    for i in range(1,m):
        j=m-i
        val+=t*w(j)*C(i)*z/((z-C(i))*(z-t*B(j))*(z-t*B(j-1)))
    return val

def centered(x):
    return (x.lo+x.hi)//2

def geometry(modified):
    # s=x^2=8187/8192. Store P_k(x) for even k and P_k(x)/x for odd k.
    den=8192
    num=8187
    s=Band(num)/den
    u2=1-s
    tau=(u2+Band(2)/m)/(4*m) if modified else Band(0)
    p=q=SCALE
    S=[Band(0)]
    even=[Band(1)]
    err=2*m*41
    for k in range(1,2*m):
        r=((2*k+1)*q*(num if k%2 else den)-k*den*p)//((k+1)*den)
        if k%2:
            # sqrt(1-s)>1/41. Each recurrence error in P_k costs
            # <1/SCALE in the contracted energy pair. x>1/2.
            e=Band(r-err,r+err)
            o=Band(q-2*err,q+2*err)
            S.append((k+1)*s*(o-e)/u2)
            even.append(e)
        p,q=q,r
    # Backward pairs contract (Theta_i, x J_i/u). Each rounding
    # perturbs this vector by at most 42/SCALE in Euclidean norm.
    T=[None]*(m+1)
    J=[None]*(m+1)
    h=SCALE
    assert tau.lo==tau.hi
    j=centered(-2*m*tau)
    for i in range(m,-1,-1):
        r=42*(m-i)
        T[i]=Band(h-r,h+r)
        J[i]=Band(j-r,j+r)
        if i:
            f,g=2*i,2*i-1
            r1,r2=(g-1,g) if i>1 else (1,1)
            h,j=(((num*f-g*(den-num))*h+(f+g)*num*j)//(den*f),
                 ((num*g-f*(den-num))*j-(f+g)*(den-num)*h)*r1//(den*f*r2))
    return even,S,T,J,tau

def axis(a,modified):
    p,S,T,J,tau=geometry(modified)
    W=[];D=[]
    for i in range(m+1):
        W.append(((1-a*C(i))*p[i]+a*S[i])/(1-a*B(i-1)))
        D.append((a*T[i]-(1-a*C(i))*J[i]/max(1,2*i))/(1-a*B(i-1)))
    return W,S,T,D,tau,p[m]-tau*S[m]

def check():
    low=Band(1600767489421228)/10**15
    high=Band(1600767489421230)/10**15
    assert level(low).lo>0 and level(high).hi<0
    h=Band(low.lo,high.hi)
    z=M+t*h
    a,b=1/z,t/z
    gamma=h*(z-t)
    W,Cx,Theta,D,tx,fx=axis(a,False)
    U,S,Phi,E,ty,fy=axis(b,True)
    R=[0]*(m+1)
    V=[0]*(m+1)
    R[m]=2*m
    ss=0
    for i in range(1,m):
        j=m-i
        A=t*gamma*w(j)/((z-C(i))*(z-t*B(j)))
        V[j]=t*gamma*w(i)/((z-t*C(j))*(z-B(i)))
        R[i]=2*i*A-2*j*V[j]
        ss+=V[j]*C(j)/(z-B(i-1))
    V[m]=t*gamma/(z-1)-t*ss
    ell=gamma*(z-t*M-1)/(z-1)-(z-t*M)*ss
    d=2*m*V[m]+ell
    A=R[m]*D[m]
    H=V[m]+ty*ell
    Z=R[m]*W[m]-d*U[m]
    Q=J=L=K=0
    p=q=r=s=0
    for i in range(1,m):
        j=m-i
        h=V[j]*Phi[j]
        v=V[j]*S[j]
        K+=(W[i]*p-D[i]*r)*v-(W[i]*q-D[i]*s)*h
        p+=R[i]*D[i]*E[j]
        q+=R[i]*D[i]*U[j]
        r+=R[i]*W[i]*E[j]
        s+=R[i]*W[i]*U[j]
        H+=W[i]*h
        Q+=D[i]*h
        L+=(1-a*N)/(1-a*B(i-1))*h
        J+=D[i]*(v*E[m]-h*U[m])
    A+=q
    Z+=s
    endpoint=-d*gamma*a*b*D[0]*fy/((1-a)*(1-b*N))
    F=A*(H-Z*L/R[m])+endpoint+d*J+K-Band(5)/8192*Z*Q
    print('F',F)
    print('P minus G',Z)
    simpler=A*H+endpoint+d*J+K-Z*Q
    print('Simpler extension',simpler)
    assert -87*SCALE < 1000*F.lo <= 1000*F.hi < -86*SCALE
    assert -393318*SCALE < Z.lo <= Z.hi < -393317*SCALE
    assert simpler.lo>SCALE

if __name__=='__main__': check()
