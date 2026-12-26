"""Independent count of ordered faces, with explicit request patterns."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

assert __debug__
L = 120000
q = 8220                       # L * 137/2000
debit = 384                    # L * 2/625
assert Q(q,L)==Q(137,2000) and Q(debit,L)==Q(2,625)


def rank_prob(d, safe):
    # safe=3 allows H, P or monochrome, safe=2 allows H or monochrome.
    # There are n neighboring rank competitors.
    return sum(Q(comb(d,n)*safe**(d-n), (n+1)*4**(d+1))
               for n in range(d+1))


def singles():
    for d in range(1,7):
        assert (d+1)*rank_prob(d,3) == 1-Q(3,4)**(d+1)
        assert (d+1)*rank_prob(d,2) == Q(3,4)**(d+1)-Q(1,2)**(d+1)
    # At 15 or more copies the allowances exceed the whole slot's cost.
    price=Q(q,L)
    assert 15*price>1
    extra = max(1-Q(3,4)**o-o*price for o in range(15))
    for s in range(4,8):
        margin = 1-2*extra-Q(1,s)
        if s<7:
            gain=rank_prob(s-1,3)-price
            assert gain>0
            margin+=gain
        assert margin>=0
        print("single",s,margin)


def counts(g, o):
    # Four equiprobable types per owner. A preferred owner requests
    # on H and P, an ordinary one requests in one of four cases.
    zero = 2**g*3**o
    sole_p = (g*zero)//2
    return zero, sole_p, 4**(g+o)-zero-sole_p


def cost_table(j):
    # 0 = inactive, 1 = just one P, 2 = any other nonempty slot.
    # b is the charge. f counts half credits for isolated cancellations.
    # Conditional on the sole P, its cancellation probability is 4K.
    entries=[]
    for row in product(range(3),repeat=3):
        active = sum(v!=0 for v in row)
        if j:
            paid = sum(v!=0 for v in row[:j])
            b = active-2+(paid==0)
            f = 2*row[j:].count(1)+(paid>=2)*row[:j].count(1)
        else:
            b = int(active>=2)
            f = 2*int(active==2 and 1 in row)
        # Check the pointwise charge for all sets of cancellations,
        # even allowing a nonsingleton slot to become inactive too.
        for after in product(*[(0,1) if v else (0,) for v in row]):
            n = sum(after)
            if j:
                new = n-2+(sum(after[:j])==0)
                p = [2 if i>=j else int(paid>=2) for i in range(3)]
            else:
                new = int(n>=2)
                p = [(1 if row.count(1)==2 else 2)*int(active==2)]*3
            used = sum(p[i] for i in range(3) if row[i]==1 and not after[i])
            assert 2*(b-new)>=used
        if b or f:
            entries.append((*row,b,f))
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
    D=1 if h==3 else 2
    M=L*rank_prob(D,3)
    K=L*rank_prob(D,2)
    floor = L*rank_prob(2,3)-q-debit
    assert floor>0 and M.denominator==K.denominator==floor.denominator==1
    M,K,floor=map(int,(M,K,floor))
    table = cost_table(j)
    nrows=0
    low=None
    # Ordered within classes. No sorting or recursion on the budget.
    for n in range(30):
        for o in range(30):
            if floor*n+q*o > L+(L//4)*j:
                continue
            assert 30*min(floor,q)>L+(L//4)*j
            w = 4**(n+o)
            for gs in positive(n,h):
                g=gs+(0,)*(3-h)
                for os in positive(o+3,3):
                    face=tuple(zip(g,[i-1 for i in os]))
                    nrows+=1
                    c=[counts(*slot) for slot in face]
                    a,b,e=c
                    balance = w*(q*o+(M-q)*n-(L//4)*j-debit*sum(g[j:]))
                    if j==0 and h<3:
                        # Add t*min(t*g, (F_b+F_c)/8), scaled by L*w.
                        empty=[w*r[0]//sum(r) for r in c]
                        for i in range(h):
                            balance+=min(768*w*g[i],1200*(sum(empty)-empty[i]))
                    for i,l,r,charge,half in table:
                        balance -= a[i]*b[l]*e[r]*(L*charge-2*K*half)
                    assert balance>=0,(face,h,j,balance)
                    val = (Q(balance,L*w),face)
                    if low is None or val<low:
                        low=val
    print(h,j,nrows,low[0],low[1])
    return nrows,low[0]


def joint():
    # Request types 0 (ordinary), 1 and 2 (preferred, using the
    # shared exterior vertex or the other one respectively).
    def quiet(t,y,w,l):
        return (w==y or l==y, w==y, l==y)[t]
    ways={}
    for a,b in product(range(3),repeat=2):
        ways[a,b]=[sum(quiet(a,0,w,l) and quiet(b,z,w,r)
                       for w,l,r in product(range(2),repeat=3))
                   for z in range(2)]
    tried=0
    for length in range(1,5):
        for pairs in product(ways,repeat=length):
            indep=prod(3 if t==0 else 2 for pair in pairs for t in pair)
            match,opp=[prod(2*ways[p][i] for p in pairs) for i in range(2)]
            assert match>=indep and match+opp>=2*indep
            tried+=1
    print("overlap lists",tried)


if __name__=="__main__":
    singles()
    joint()
    rows=[check(h,j) for h in range(4) for j in range(h+1) if (h,j)!=(1,1)]
    print("ordered rows",sum(n for n,_ in rows))
    print("minimum with preferred slots",min(v for n,v in rows[1:]))
