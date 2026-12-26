from fractions import Fraction as F
from itertools import combinations_with_replacement
# Scale all probabilities by six. F is the maximum of its supporting lines.
P=(0,2,4,5,6)
T=(0,113,247,348,500)
def G(z):
 return max(T[i]+(z-P[i])*F(T[i+1]-T[i],P[i+1]-P[i]) for i in range(4))
for x,y,z in combinations_with_replacement(P,3):
 assert 216*(G(x)+G(y)+G(z)) >= 1000*(6*(x*y+x*z+y*z)-2*x*y*z)
types=[(0,4,258),(3,6,90),(4,6,57),(0,3,350),(3,6,350)]
types+= [(b,a,c) for a,b,c in types]
def audit(i=0,A=F(1),B=F(1),pay=0):
 if pay>=500:return 0
 assert G(6-3*A-3*B)<=pay
 return 1+sum(audit(j,A*F(a,6),B*F(b,6),pay+c) for j,(a,b,c) in enumerate(types) if j>=i)
print('PASS underfunded cases',audit())
