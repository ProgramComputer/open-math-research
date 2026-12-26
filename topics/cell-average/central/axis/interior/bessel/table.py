"""Generate real Taylor data by the Bessel series in high precision."""
from decimal import Decimal as D, localcontext
from math import factorial
import numpy as np

PI='3.1415926535897932384626433832795028841971693993751'
GA='0.57721566490153286060651209008240243104215933593992'
def tables():
    with localcontext() as c:
        c.prec=340
        zero=D(0);pi=D(PI);ga=D(GA)
        HH=[zero]
        for k in range(1,1200):HH.append(HH[-1]+1/D(k))
        out=np.zeros((1041,37,2))
        for j in range(3,1041):
            x=D(j)/4; z=-x*x
            P=U=B=V=zero
            for k in range(j+100,0,-1):
                P=(P+1)*z/(k*k)
                U=(U+k)*z/(k*k)
                B=(B+HH[k])*z/(k*k)
                V=(V+k*HH[k])*z/(k*k)
            P+=1
            L=x.ln()+ga
            R=[2*(V-L*U)-P, -4*x*(B-L*P)]
            I=[-pi*U,2*x*pi*P]
            for d in (R,I):
                for k in range(35):
                    p=d[k-1] if k else zero
                    d.append(-((k*k-1)*d[k+1]+4*x*d[k]+4*p)/(x*(k+1)*(k+2)))
            out[j,:,0]=R;out[j,:,1]=I
        return out
if __name__=='__main__':
    A=tables()
    print(A[64,:2,:]);print(np.max(abs(A))*1.)
    weights=np.arange(37)*0.125**np.arange(37)*8
    for w in [0.125**np.arange(37),weights,weights*np.maximum(0,np.arange(37)-1)*8]:
        print(np.max(np.sum(np.abs(A)*w[None,:,None],axis=1)))
