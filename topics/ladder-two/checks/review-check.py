from itertools import combinations
import sympy as s
from sympy.polys.matrices import DomainMatrix

t,z=s.symbols('t z')
edges=[(0,1),(2,3),(4,5),(0,2),(1,3),(2,4),(3,5)]
pieces=[]
for k in (1,2):
    for es in combinations(edges,k):
        if k==2 and not set(es[0]).intersection(es[1]):
            continue
        mask=sum(1<<v for v in set().union(*map(set,es)))
        if mask&3:
            pieces.append(mask)
def swap(mask):
    return ((mask&21)<<1)|((mask&42)>>1)
def row(mask):
    transitions={}
    def scan(used,w):
        if used&3==3:
            dst=used>>2
            dst=min(dst,swap(dst))
            transitions[dst]=transitions.get(dst,0)+w
            return
        bit=1 if not used&1 else 2
        scan(used|bit,w)
        for piece in pieces:
            if piece&bit and not piece&used:
                scan(used|piece,w*t)
    scan(mask,1)
    return transitions
states=[0]
for source in states:
    for target in sorted(row(source)):
        if target not in states:
            states.append(target)
T=s.Matrix([[row(i).get(j,0) for j in states] for i in states])
c=[1+2*t,6*t,t*(1+7*t-t*t),t*t*(1+t),t**3*(t-1),-t**4]
den=1-sum(v*z**i for i,v in enumerate(c,1))
den_graph=(s.eye(6)-z*T).det(method='domain-ge')
num_graph=(s.eye(6)-z*T)[1:,1:].det(method='domain-ge')
assert s.expand(den-den_graph)==0
assert s.expand(num_graph-(1-t*z-t*z**2-t*t*z**3))==0
print(states,T,flush=True)
U=(T*T).applyfunc(s.expand)
pairs=list(combinations(range(6),2))
W=s.Matrix([[s.expand(U[i,k]*U[j,l]-U[i,l]*U[j,k]) for k,l in pairs] for i,j in pairs])
char=DomainMatrix.from_Matrix(W,fmt='dense').charpoly()
assert len(char)==16
import setup
for i,ch in enumerate(char[1:]):
    p=s.Poly(-ch.as_expr().subs(t,-t),t)
    assert [int(p.nth(j)) for j in range(p.degree()+1)]==list(setup.ext(2)[i])
print('Independent graph transfer determinant, cofactor and wedge-square characteristic polynomial passed.')
