from fractions import Fraction as Q

free_m = [1000, 276, 386, 770]
free_L = Q("5.1")
B = [1,0,0,1]
M = [[1,2,1,4],[-1,0,1,0],[1,-2,1,0],[-1,2,0,3]]
X = [[1,1,0,2],[-1,1,0,0],[1,0,0,1],[0,0,0,0]]
for row, w in zip(M,free_m):
    assert sum(abs(x)*z for x,z in zip(row,free_m)) <= free_L*w


def c_mark(u, L, q):
    T = [[u,u,u*u,u], [u,u,u*u,u], [2*u,0,3*u*u+u**3,2*u], [0,0,u**3,u*u]]
    R = [[2,2,u,1],[-2,0,-u,-1],[2,-2,u,1],[-2,2,-u,-1]]
    for row,w in zip(T,q):
        assert sum(x*y for x,y in zip(row,q)) <= L*w
    R_norm = max(sum(abs(a)*b for a,b in zip(row,q))/w for row,w in zip(R,free_m))
    X_norm = max(Q(sum(abs(a)*b for a,b in zip(row,free_m)),w) for row,w in zip(X,q))
    B_norm = sum(a*b for a,b in zip(B,free_m))
    V_norm = Q(1,min(free_m))
    A0_norm = 2*q[0]+u*q[2]+q[3]
    W0_norm = 1/Q(min(q[:3]))
    A_sum = A0_norm+B_norm*R_norm/(L-free_L)
    W_sum = W0_norm+X_norm*V_norm/(L-free_L)
    return A_sum*W_sum/L


def c_plus(u, L, q):
    T = [[u,u,u*u,u], [u,u,u*u,u], [2*u,0,3*u*u+u**3,2*u], [0,0,u**3,u*u]]
    for row,w in zip(T,q):
        assert sum(x*y for x,y in zip(row,q)) <= L*w
    R_norm = 2*q[0]+2*q[1]+u*q[2]+q[3]
    X_norm = max(Q(4,q[0]),Q(4,q[1]),Q(2,q[2]))
    A0_norm = 2*q[0]+u*q[2]+q[3]
    W0_norm = 1/Q(min(q[:3]))
    A_sum = A0_norm+2*R_norm/(L-8)
    W_sum = W0_norm+X_norm/(L-8)
    return A_sum*W_sum/L


v=23
r=Q("2.0167")
c1,L1=Q(9,8),Q(53,8)
c2,L2=Q(4),Q(119)
C1 = c_mark(c1,L1,[358,358,1000,266])
C2 = c_mark(c2,L2,[168,168,1000,625])
Cp = c_plus(Q(5,4),Q(33,4),[337,337,1000,293])
assert C1 < 36 and C2 < Q(".286") and Cp < 200

ratio1=L1/v
ratio2=L2/v
low=C2/(c2-1)/(ratio2-1)*ratio2
high=C1/(c1-1)/(1-ratio1)
hyp=Q(".5")/(1-Q("3.6")/v)

# Strict rational bounds on each relative error proportional to a geometric power.
rates = [Q(".963"),Q(".975"),Q(".961"),Q(".807")]
assert (r/c1)**2*ratio1 < rates[0]**2
assert (r/c2)**5*ratio2**2 < rates[1]**5
assert r**5*(Q("3.6")/v)**2 < rates[2]**5
assert r/Q("2.5") < rates[3]
assert high < 400 and low < Q(".119") and hyp < Q(".593")
s = 266
errors = 400 * rates[0]**s + Q(".119") * rates[1]**s + Q(".593") * rates[2]**s + 10_000 * rates[3]**s
assert errors < Q(".05")
assert (2*s + 4)//5 >= 107
print("weighted transfers and closing inequality at cap 266 passed")
