"""Independent monomial contractions and residual check against cert.cpp.

No import from the author scripts. Each input is a dyadic test point, and
the reported C++ interval endpoints are interpreted as exact rationals.
"""
from fractions import Fraction as F
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def add(a,b):
    c=list(a)+[F(0)]*max(0,len(b)-len(a))
    for i,v in enumerate(b):
        c[i]+=v
    return c

def mul(a,s):
    return [s*v for v in a]

def sub(a,b):
    return add(a,mul(b,-1))

def conv(a,b):
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            r[i+j]+=x*y
    return r

def dot(a,b):
    assert len(a)<=len(b)
    return sum(x*y for x,y in zip(a,b))

def even_legendre(m):
    p,q=[F(1)],[F(0),F(1)]
    even=[p]
    for i in range(1,2*m):
        p,q=q,mul(sub(mul([F(0)]+q,2*i+1),mul(p,i)),F(1,i+1))
        if i%2:
            assert not any(q[1::2])
            even.append(q[::2])
    return even

class Axis:
    def __init__(self,m,p,a,x,modified):
        self.a=a
        self.m=m
        self.p=p
        self.s=x*x
        self.powers=[self.s**i for i in range(2*m+1)]
        self.tau=(1-self.s+F(2,m))/(4*m) if modified else F(0)
        self.W=[] # Monic up to the Legendre normalization.
        self.E=[] # Christoffel increments for evaluation at 1.
        self.K=[[]] # x times odd kernel.
        D=[F(0)]
        old=[]
        xi=[]
        for i in range(m+1):
            self.W.append(add(p[i],mul(D,a/(1-a*sum(D)))))
            D=add(D,mul(p[i],4*i+1))
            if i<m:
                now=mul(D,1/(1-a*sum(D)))
                self.E.append(sub(now,old))
                old=now
            if i:
                xi=[2*k*z for k,z in enumerate(p[i])]
                self.K.append(mul(xi,1/(1-a*sum(xi))))
        # Recover the projection entirely from its action on the top p_m.
        self.top=add(mul(p[m],1-a*sum(xi)),mul(xi,a))
        self.f=dot(sub(p[m],mul(xi,self.tau)),self.powers)
        div=[F(0)]
        for i in range(2*m):
            div.append(self.s*div[-1]+F(1,2*i+1)-a)
        self.start=(self.tau+a*self.f+self.f*(1-self.s)*dot(p[m],div))/dot(p[m],self.powers)
        self.degrees=sub(mul(self.powers,self.start),mul(div,self.f*(1-self.s)))
        assert dot(p[m],self.degrees)==self.tau+a*self.f

def build(x,y,gamma,modified):
    # Direct increments of the even endpoint kernel, coupled to odd kernels.
    m=x.m
    mat=[[F(0)]*(m+1) for _ in range(m+1)]
    for i in range(1,m+1):
        for k,value in enumerate(x.K[i]):
            for l,other in enumerate(y.E[m-i]):
                mat[k][l]+=gamma*x.a*y.a*value*other
    if modified:
        extra=gamma-sum(map(sum,mat))
        for k,value in enumerate(x.top):
            mat[k][0]+=extra*value
    return mat

def change_basis(mat,x):
    # Triangular elimination in x to obtain coefficients of W_i.
    z=[list(row) for row in mat]
    rows=[None]*(x.m+1)
    for k in range(x.m,-1,-1):
        rows[k]=mul(z[k],1/x.W[k][k])
        for j,c in enumerate(x.W[k]):
            z[j]=sub(z[j],mul(rows[k],c))
    assert not any(any(row) for row in z)
    return rows

def apply_x(mat,weights):
    return [dot(row,weights) for row in zip(*mat)]

def at(mat,x,y):
    return dot(apply_x(mat,x.powers),y.powers)

def value(m,t,h,x,y,rev):
    p=even_legendre(m)
    z=m*(2*m+1)+t*h
    gamma=h*(z-t)
    a,b=1/z,t/z
    if rev:a,b=b,a
    X,Y=Axis(m,p,a,x,rev),Axis(m,p,b,y,not rev)
    P=build(X,Y,gamma,rev)
    G=[list(row) for row in zip(*build(Y,X,gamma,not rev))]
    diff=[sub(r,s) for r,s in zip(P,G)]
    w=change_basis(diff,X)
    R=[]
    for i,row in enumerate(w):
        j=m-i
        R.append(row[j]/Y.W[j][j])
        assert not any(sub(row,mul(Y.W[j],R[-1])))
    d=-R[0]
    T=at(diff,X,Y)
    # Apply the tensor projection to the full determinant numerator.
    num=sub(conv(apply_x(P,X.degrees),apply_x(G,X.powers)),
            conv(apply_x(G,X.degrees),apply_x(P,X.powers)))
    direct=dot(num,Y.degrees)
    Gamma=gamma*a*b
    residual=sum(map(sum,diff))-sum(apply_x(diff,X.powers))
    M=direct-X.f*Y.f*Gamma*residual
    # Evaluate the defect in (11) independently using full projected rows.
    Grows=change_basis(G,X)
    norms=[X.E[i][-1]/X.W[i][-1] for i in range(m)]
    H=[dot(row,Y.degrees)+Y.f*Gamma*k for row,k in zip(Grows,norms)]
    Q=sum(dot(X.W[i],X.degrees)*H[i] for i in range(1,m))
    N=m*(2*m-1)
    C=sum((1-a*N)*H[i]/(1-a*i*(2*i-1)) for i in range(1,m))
    A=dot(apply_x(diff,X.degrees),Y.powers)+d*X.start*dot(Y.W[m],Y.powers)
    rho=F(0) if rev else 1-X.s
    return M-T*(A*C/R[m]+(rho-1)*Q)+X.start*(T*H[0]+d*at(G,X,Y)*dot(Y.W[m],Y.degrees))

def run():
    assert __debug__
    count=0
    src=Path(__file__).with_name('sample.cpp')
    with TemporaryDirectory(dir=src.parent) as td:
        path=Path(td).resolve()/'sample'
        for m in range(9,17):
            subprocess.run(['clang++','-std=c++17','-O3','-ffp-contract=off',
                            '-DORDER='+str(m),str(src),'-o',str(path)],check=True)
            output=subprocess.check_output([str(path)],text=True)
            lines=output.splitlines()
            assert len(lines)==16
            for line in lines:
                fields=line.split()
                assert int(fields[0])==m
                t,h,x,y=(F(int(k),16) for k in fields[1:5])
                f=value(m,t,h,x,y,int(fields[5]))
                c,r=(F(float.fromhex(k)) for k in fields[6:])
                assert abs(f-c)<=r, (line,float(f),float(f-c))
                count+=1
            print('PASS order',m,'both orientations',flush=True)
    print('PASS',count,'exact direct contractions enclosed by projected()')

if __name__=='__main__':
    run()
