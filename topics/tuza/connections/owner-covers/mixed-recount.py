"""Second calculation. Condition on each set of prepaid slots separately.
Use exact terminating decimal arithmetic in units of 1260 per purchase.
"""
from decimal import Decimal as D, getcontext, Inexact
from fractions import Fraction
from itertools import product
from math import prod
from functools import lru_cache

getcontext().prec = 440
getcontext().traps[Inexact] = True
U = D(1260)  # divisible by 1,...,7 and by 24*3 up to powers of 2
q, t, p = U * D(".0685"), D(".11"), D(".75")
payment = {0: 0, 2: 0, 3: D(".15625"), 4: D(".5"), 5: D(".5"), 6: D(".5"), 7: 1}


@lru_cache(None)
def menu(s, d):
    # Consider all positive degrees up to d. Integrals by binomial expansion.
    from math import comb
    def integral(a, b, f):
        return sum(U * comb(f,j) / (j+1) * (-1)**j *
                   (b**(j+1)-a**(j+1)) for j in range(f+1))
    entries = []
    for f, l in product(range(d+1), repeat=2):
        if 1 <= f+l <= d:
            M = integral(D(0), D(".25"), f) * p**l
            K = integral(D(".25"), D(".5"), f) / 2**l
            entries.append((M-q+l*(U*7/64-allowance(s)), K))
    assert min(entries)[0] >= U/20
    return entries


def allowance(s):
    return U * (D(".086") if s==2 else D(".079"))


class Item:
    def __init__(self,h,s,g,n):
        self.id = s,g,n
        self.s, self.g, self.rest = s,g,n-g
        self.still, self.free = p**n, p**(n-g)/2**g
        self.coins = [(j,w) for j,w in enumerate((1-payment[s],payment[s])) if w]
        if not s:
            self.lb = q*n
            return
        self.opts = menu(s, min(3 if h==2 else 2,s-1) if h>1 else s-1)
        self.allow = allowance(s)
        low = self.allow-U*self.still/24
        assert low>0 and (n<2 or low >= U/20)
        debit = U*payment[s]/s+U*(1-payment[s])*t*t
        assert debit <= U/7
        self.lb = g*min(self.opts)[0]+(n-g)*min(q,low)-debit


def check(face):
    H = range(3)
    F = [a.free for a in face]
    S = [a.still for a in face]
    active = [i for i in H if face[i].s]
    delta = D(0)
    late, cancel, select = [[D(0) for _ in H] for _ in range(3)]
    for choices in product(*(a.coins for a in face)):
        J = [i for i,(paid,_) in enumerate(choices) if paid]
        prob = prod(w for _,w in choices)
        # Expected charge above two, excluding the labels.
        if J:
            cost = 1-sum(F)+prod(F[i] for i in J)
        else:
            cost = (1-F[0])*(1-F[1])*F[2]+(1-F[1])*(1-F[2])*F[0]
            cost += (1-F[2])*(1-F[0])  # includes all three active
        delta -= U * prob * cost
        for i in active:
            j,k = (i+1)%3,(i+2)%3
            a,b,c = face[i],face[j],face[k]
            if not J:
                bonus = F[j]*(1-F[k])+F[k]*(1-F[j])
                bonus -= F[j]*F[k]*(b.g+c.g)/4
                credit = 2*F[i]*bonus
                fee = U*S[i]/24*(1-F[j]*F[k]/2)
                # Chance of selection times probability that i isn't prepaid.
                factor = (F[j]+F[k])/2
                if not b.s: factor = max(factor,F[k])
                if not c.s: factor = max(factor,F[j])
                select[i] += prob * (1-S[i]) * factor
            elif i not in J:
                credit,fee = 2*F[i],U*S[i]/24
            else:
                f = prod(F[x] for x in J if x!=i)
                u = prod(S[x] for x in J if x!=i)
                credit = F[i]*((1-f)+(1-u))
                fee = U*S[i]/24
                fee -= fee*f/(1 if len(J)==1 else 3)
            assert credit>=0 and fee>=0
            late[i] += prob*fee
            cancel[i] += prob*credit
    for i,a in enumerate(face):
        if not a.s:
            delta += q*a.rest
            continue
        # Minimum among all possible splits, including a mandatory donor if g=0.
        single = a.allow-late[i]
        delta += min((a.rest-z)*q+single*z for z in range(int(a.g==0),a.rest+1))
        def prices(opts):
            return a.g*min(m+k*cancel[i] for m,k in opts)
        charge = prices(a.opts)
        delta += charge
        r = payment[a.s]
        delta -= U*r/a.s
        if r<1:
            v = min(2*t, select[i]/(1-r))
            delta += (1-r)*((U/a.s)*(2*t*v*a.s-t*t*a.s-v*v))
    assert delta>=0, (delta,[a.id for a in face])
    return delta


def audit(h):
    sizes = (2,3,4,5,6) if h==1 else (2,3,4,5,7)
    # Independently group by h before pruning. Keep all low-bound triples.
    d = sorted([Item(h,s,g,n) for s in sizes for n in range(1,29)
                for g in range(n+1)], key=lambda a:a.lb) if h else []
    ordinary = [Item(h,0,0,n) for n in range(29)]
    def visit(entries,left,room,start):
        if left==0:
            yield entries
            return
        pool = d if left>3-h else ordinary
        for i in range(start,len(pool)):
            a = pool[i]
            if a.lb + sum((d if j>3-h else ordinary)[0].lb
                          for j in range(1,left)) > room: break
            yield from visit(entries+(a,),left-1,room-a.lb,0 if left==4-h else i)
    best,count = U*10,0
    for x in visit((),3,U,0):
        count += 1
        best = min(best,check(x))
    print(h,count,Fraction(best)/1260,flush=True)


def distinguished():
    # The first slot has some degree-three allowance. Sort only the other two.
    sizes=(2,3,4,5,7)
    low=sorted((Item(3,s,g,n) for s in sizes for n in range(1,29)
                for g in range(n+1)), key=lambda x:x.lb)
    count=0
    best=U*10
    for n in range(1,29):
        for s,g in product((4,5,7),range(1,n+1)):
            a=Item(2,s,g,n)
            for j,b in enumerate(low):
                room=U-a.lb-b.lb
                if room<b.lb: break
                for k in range(j,len(low)):
                    c=low[k]
                    if c.lb>room: break
                    count+=1
                    best=min(best,check((b,c,a)))
    print("mixed",count,Fraction(best)/1260,flush=True)


if __name__=="__main__":
    if not __debug__: raise SystemExit("Enable assertions")
    assert U-2*(U*(1-p**5)-5*q) > U/7
    for h in range(4): audit(h)
    distinguished()
