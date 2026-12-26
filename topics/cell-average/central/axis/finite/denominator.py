"""Check the bounds for H at m=4,...,149. Python 3.10+, assertions enabled."""
from fractions import Fraction as F

def bound(m):
    def C(i):return i*(2*i+1)
    def B(i):return (i+1)*(2*i+1)
    M=C(m)
    def g(i):return F(2*i*(M-B(i)), (4*i+1)*(M-C(i)))
    S=F(0)
    for j in range(1,(m+1)//2):
        i=m-j
        upper=F(4*(M+3)*(4*i+1)*(4*j+1),(M-B(i))*(M-B(j)))*(g(j)-g(i))
        pair=F((2*m+4)*M,(M-B(i-1))*(M-B(j-1)))
        assert upper>0
        S+=2*upper*pair
    return S
if __name__=='__main__':
    s=max((bound(m),m) for m in range(4,150))
    assert s[0]<7
    print('PASS m=4,...,149. Maximum',float(s[0]),'at',s[1])
