"""Independent pattern count for the oriented two-mark cover.

Generalizes the ordered count in uniform-review.py. Does not import either
author checker or any other local module.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb

assert __debug__
L=120000
q=8220
debit=384
assert Q(q,L)==Q(137,2000) and Q(debit,L)==Q(2,625)


def rank_prob(d,safe):
    # safe=3 allows H, P or monochrome, safe=2 allows H or monochrome.
    return sum(Q(comb(d,n)*safe**(d-n),(n+1)*4**(d+1)) for n in range(d+1))


def counts(g,o):
    # Inactive, single P only, multiple P only, at least one permanent.
    inactive=2**g*3**o
    sole=g*inactive//2
    no_permanent=3**(g+o)
    return inactive,sole,no_permanent-inactive-sole,4**(g+o)-no_permanent


def cost_table(j):
    # An entry p[i] is the number of half credits if slot i's sole P cancels.
    # Verify the pointwise allocation on all after-states, independently of
    # any dependencies between cancellations in different slots.
    entries=[]
    checked=0
    for row in product(range(4),repeat=3):
        active=sum(v!=0 for v in row)
        if j:
            paid=sum(v!=0 for v in row[:j])
            b=active-2+(paid==0)
            inside=int(paid>=2)+int(3 in row[:j])
            p=[(inside if i<j else 2) if v==1 else 0 for i,v in enumerate(row)]
        else:
            b=int(active>=2)
            p=[(3-row.count(1)) if v==1 and active==2 else 0 for v in row]
        transitions=[(0,),(0,1),(0,1),(1,)]
        for after in product(*(transitions[v] for v in row)):
            n=sum(after)
            new=n-2+(sum(after[:j])==0) if j else int(n>=2)
            used=sum(p[i] for i in range(3) if not after[i])
            assert 2*(b-new)>=used
            checked+=1
        if b or any(p):
            entries.append((*row,b,*p))
    assert checked==216
    return entries


def positive(t,k):
    if not k:
        if not t:
            yield ()
    elif k==1:
        if t>0:
            yield (t,)
    else:
        for a in range(1,t-k+2):
            for tail in positive(t-a,k-1):
                yield (a,)+tail


def check(h,j):
    M,K,M1,K1=[L*rank_prob(d,safe) for d in (2,1) for safe in (3,2)]
    assert all(v.denominator==1 for v in (M,K,M1,K1))
    M,K,M1,K1=map(int,(M,K,M1,K1))
    floor=M-q-debit
    assert floor>0 and 30*min(floor,q)>L+(L//4)*j
    assert M1-M>=debit//2 and K1>K
    table=cost_table(j)
    nrows=0
    low=None
    for n in range(30):
        for o in range(30):
            if floor*n+q*o > L+(L//4)*j:
                continue
            w=4**(n+o)
            for gs in positive(n,h):
                g=gs+(0,)*(3-h)
                for os in positive(o+3,3):
                    face=tuple(zip(g,[i-1 for i in os]))
                    nrows+=1
                    c=[counts(*slot) for slot in face]
                    a,b,e=c
                    balance=w*(q*o+(M-q)*n-(L//4)*j-debit*sum(g[j:]))
                    if j==0:
                        # t*min(t*g,(F_b+F_c)/8), scaled by L*w.
                        empty=[w*r[0]//sum(r) for r in c]
                        for i in range(h):
                            balance+=min(768*w*g[i],1200*(sum(empty)-empty[i]))
                    x=y=z=0
                    for i,l,r,charge,p0,p1,p2 in table:
                        multiplicity=a[i]*b[l]*e[r]
                        balance-=multiplicity*L*charge
                        x+=multiplicity*p0
                        y+=multiplicity*p1
                        z+=multiplicity*p2
                    # Each sole P is canceled with conditional probability 4K_d.
                    # Use the marked slot of smallest gain at h=3.
                    balance+=2*K*(x+y+z)
                    if h==3:
                        balance+=min(w*g[i]*(M1-M-debit//2)+2*(K1-K)*credit
                                     for i,credit in enumerate((x,y,z)))
                    assert balance>=0,(face,h,j,balance)
                    val=(Q(balance,L*w),face)
                    if low is None or val<low:
                        low=val
    print(h,j,nrows,low[0],low[1])
    return nrows,low[0]


def orientations():
    edges=((0,1),(1,2),(2,0))
    for selected in product((0,1),repeat=3):
        arcs=[(e[s],e[1-s]) for e,s in zip(edges,selected)]
        assert any(b==c and a!=d for a,b in arcs for c,d in arcs)
    print("directed triangles",8)


if __name__=="__main__":
    orientations()
    rows=[check(h,j) for h in range(4) for j in range(h+1) if (h,j)!=(1,1)]
    print("ordered rows",sum(n for n,_ in rows))
    print("minimum with preferred slots",min(v for n,v in rows[1:]))
