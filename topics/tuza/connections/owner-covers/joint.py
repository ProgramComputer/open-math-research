from itertools import combinations_with_replacement
from fractions import Fraction as F
def cost(a,b,c):
 return 1-a*b-a*c-b*c+2*a*b*c
# All triples (i,j,k) at one position with i+j+k=n. Probabilities x,y
# of no requests in the cut cover and in the all-marks cover respectively.
def positions(n):
 for i in range(n+1):
  for j in range(n-i+1):
   k=n-i-j
   yield n,6*i+3*j+2*k,3**n,4**n,(i==0)*2**k,2**j*3**k,(i,j,k)
def test():
 per=[list(positions(n)) for n in range(14)]
 total=0
 best=None
 for n in range(1,14):
  count=0
  for a,b,c in combinations_with_replacement(range(n+1),3):
   if a+b+c!=n: continue
   for _,u,x,X,p,P,t in per[a]:
    for _,v,y,Y,q,Q,r in per[b]:
     for _,w,z,Z,s,S,h in per[c]:
      den=X*Y*Z
      d=P*Q*S
      C=den-x*y*Z-x*Y*z-X*y*z+2*x*y*z
      A=d-p*q*S-p*Q*s-P*q*s+2*p*q*s
      # C/den + 2/11 A/d <= 3/44 n + 23/396 W
      W6=u+v+w
      gain=(162*n+23*W6)*den*d-2376*C*d-432*A*den
      assert gain>=0
      count+=1
      if best is None or gain*best[1]<best[0]*den*d*W6: best=gain,den*d*W6,t,r,h
  print(n,count)
  total+=count
 print('PASS',total,'minimum slack per W',F(best[0],396*best[1]),best[2:])
if __name__=='__main__':
 test()
