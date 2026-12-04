from setup import *
a=ext(2);r=a[0]//2
assert r==2*x**4+14*x**3+8*x**2+x
b=r
for v in a[1:]:
 b=b*r+v
 assert min(b)>=0
def pos(f,B):
 return min(f)>=0 and f!=0 or min(list(f)[:-2])>=0 and f[f.degree()-1]+B*f.leading_coefficient()>0 and f.leading_coefficient()<0
for n in range(1,41):
 B=[0,2,12,12,25,25][n] if n<=5 else 100
 assert pos(D[n-1],B)
 if n>=10:assert pos(D[n-1]-r*D[n-3],100)
for n in range(1,7):
 for B in [2,12,25,100]:
  if n<={2:1,12:3,25:5,100:6}[B]:assert (-1)**n*L[n](B)>0
for n in range(2,8):assert (-1)**n*(L[n](100)+133*L[n-1](100))>0
b=-133
for i,v in enumerate(c):
 b=(b*133 if i else b)+(-1)**(i+1)*v(100)
 assert b>0
print('pass')
