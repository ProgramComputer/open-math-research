from flint import fmpz_poly as P
x=P([0,1]);t=-x
c=[1+2*t,6*t,t*(1+7*t-t*t),t*t*(1+t),t**3*(t-1),-t**4]
num=[P([1]),-t,-t,-t*t]
L=[]
for n in range(42):L.append(sum((a*b for a,b in zip(c,L[::-1])),num[n] if n<len(num) else P()))
D=[L[n]**2-L[n-1]*L[n+1] for n in range(1,len(L)-1)]
def newton(c,m):
 a=[len(c)]
 for i in range(1,m+1):a.append(sum((j*k for j,k in zip(c,a[:0:-1])),P())+(i*c[i-1] if i<=len(c) else 0))
 return a
def ext(stride):
 a=newton(c,30*stride)
 b=[(a[i]**2-a[2*i])//2 for i in range(0,15*stride+1,stride)]
 q=[P([-1])]
 for i in range(1,16):
  v=-sum((j*k for j,k in zip(q,b[i:0:-1])),P())
  assert not v%i
  q.append(v//i)
 return q[1:]
