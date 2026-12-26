from fractions import Fraction as F
from math import comb
def card(n):
 nodes=list(range(1-n,n+1)); deg=2*n-1
 def row(j):
    # Coeff of Bernstein via Cauchy expansion in x,(1−x)
    p=[F(1)]
    for i in nodes:
        if i==j: continue
        p=[F(-i*a+(1-i)*b,j-i) for a,b in zip(p+[0],[0]+p)]
    return [x/comb(deg,k) for k,x in enumerate(p)]
 Q=[row(j) for j in nodes]
 Peano=[]
 for i in nodes[1:-1]:
    Peano.append([sum((j-i)*p[k] for j,p in zip(nodes,Q) if j>i)-
        (F(k,deg)-i if i<=0 else 0) for k in range(deg+1)])
 bound=[max(abs(x) for x in a) for a in Peano]
 return max(sum(abs(x) for x in row) for row in zip(*Q)),sum(bound),bound
if __name__=='__main__':
 for n in [10,12,14,16]:
  A,B,L=card(n)
  print(n,float(A),float(B),[round(float(q),5) for q in L[n-1:]])
