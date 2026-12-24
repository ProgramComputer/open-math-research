"""Independent finite checks of Theorem 41 of the working paper shared by Ruilin Shi.

Use Python 3.10+ with assertions. No imports from the working paper.
The line numbers in this file refer to the pinned Tuza_Exchanges.tex.
These are necessary finite tests, not a verification of the graph reasoning.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil


if not __debug__:
    raise SystemExit("Assertions required. Remove -O and unset PYTHONOPTIMIZE.")


def edge(pair):
    assert len(pair) == len(set(pair)) == 2
    return "".join(sorted(pair))


def family(spec):
    """A word xyz is a triangle, uvxy a book with base uv and tips x,y."""
    support = set()
    score = 0
    for word in spec.split():
        assert len(word) == len(set(word)) in (3, 4), word
        for pair in combinations(word, 2):
            if len(word) == 4 and pair == tuple(word[2:]):
                continue
            e = edge(pair)
            assert e not in support, (word, spec, e)
            support.add(e)
        score += len(word)
    return support, score


def check_exchanges():
    # A tax is an allowance for changing other groups, not a read of an
    # external certificate. The extra edges are exactly the newly used
    # edges outside the old named groups.
    counts = []

    def check(line, old, extra, new, gain, tax=0, lost=None):
        before, a = family(old)
        after, b = family(new)
        assert after - before == {edge(e) for e in extra.split()}, (
            line, after - before, extra
        )
        assert b - a - tax == gain, line
        if lost is not None:
            assert before - after == {edge(e) for e in lost.split()}, line
        counts.append(line)

    check(163, "urax usby abxy", "rs", "urs rax sby uay ubx", 3)
    check(169, "uyv urxz ywxz", "vr xz", "uvr uyx rxz yzw", 1)
    check(169, "urxz ywxz", "yr xz", "urx yrz xwyz", 2)
    check(193, "uvw urax usby abxy", "vr ws", "uvr uws rax sby uay ubx", 3)
    for w in "wb":
        for line, extra, new in (
            (201, "wr ws", "uva uwr vws ays axbr"),
            (202, "vr ws", "urx vws abx ays vaur"),
        ):
            def subst(s):
                return s.replace("w", w)
            check(line, subst("uvw urax vsay abxy"), subst(extra), subst(new), 1)
    check(269, "auci xvcj", "av xu", "aui xvj avc xuc", 4)
    check(269, "auci xvci", "av xu", "aui xvi avc xuc", 4)
    for line, book, target, extra, new in (
        (281, "xucd", "ycdv", "au av", "axu ayv cdu xycd"),
        (282, "xucd", "vcdy", "au av", "axu ayv cxy cduv"),
        (283, "aucd", "ycdv", "xu av", "axu ady cdu cvay"),
        (284, "aucd", "vcdy", "xu av", "adv cdu cvy axuy"),
    ):
        check(line, " ".join(("axy",book,target)), extra, new, 2)
    for line, book, target, extra, new in (
        (307, "xrpq", "pdqy", "xd rz", "dpy dqx rpq xzry"),
        (308, "zrpq", "pdqy", "xd rx", "dxy rxz pyz pqdr"),
        (309, "xrpq", "pyqd", "xd rz", "rpq rxz qxy dpxy"),
        (310, "zrpq", "pyqd", "xd rx", "dxy rpq rxz yzpq"),
    ):
        check(line, " ".join(("xyz",book,target)), extra, new, 1, tax=1)
    for book in ("txck","tcxk"):
        check(562, f"uvx uwy yrxc wbtk {book}", "vw by ur",
              "uvw bwy cry ctx ktbw uxry", 2)
    for line, book, new in (
        (570, "axct", "acr bwy ruy uvw uxac txby"),
        (571, "atcx", "act aux bwy uvw txby rucy"),
    ):
        check(line, f"uvx uwy urac ybxt {book}", "vw bw ry", new, 2)
    check(1210, "axy uvxy", "au", "vxy auxy", 0, lost="uv")
    check(1809, "sdax seby abxy", "", "dax eby say sbx", 0, lost="sd se ab")
    check(1902, "ruv rwz", "uw uz vz vd ud", "uwrz rvz uvd", 2, tax=2)
    for line, book, new in (
        (2045, "zatb", "ruw rzt atv abz evbr"),
        (2046, "tazb", "ruw rzt abe erv tvab"),
    ):
        check(line, f"ruv rwz {book} veab", "uw rt re vt", new, 1, tax=1)
    assert len(counts) == 27
    print("Exchange support checks", len(counts))



WEIGHT = F(4, 3)
HALF = F(1, 2)


def outcomes(n):
    return product((0, 1), repeat=n)


def prob(n, test):
    return F(sum(test(*z) for z in outcomes(n)), 2**n)


def check_events():
    # L723,735. Average cost for a red edge used at two demands.
    activate = lambda a, b, t: a == b != t
    assert prob(4, lambda a,b,x,y: activate(a,b,x) or activate(a,b,y)) == F(3,8)
    # L738. Cost of the cheaper of the classes and crossing demands.
    assert prob(5, lambda z,x,y,u,v: min((x!=z)+(y!=z),(u==z)+(v==z))) == F(5,8)
    # L2674-2847, special recipients. In the mixed case, conditioning
    # on any one request leaves c,d fresh, and e free or fixed to b.
    # On the exceptional test at d use the different isolated event.
    def mixed_switch(c, d, e):
        return d == 0 and (c == 0 or c == e == 1)
    assert prob(3, mixed_switch) == F(3,8)
    assert prob(2, lambda c,d: mixed_switch(c,d,1)) == F(1,2)
    assert prob(5, lambda a,b,c,d,t: a==b==d!=c==t) == F(1,16)
    # The mixed-case extra designation and X1 cancellation, L4102,4473.
    assert prob(4, lambda a,b,c,d: a==d==c!=b) == F(1,8)
    for parity in (0,1):
        assert prob(5, lambda a,b,c,d,t: a==d==c!=b and t==a^parity) == F(1,16)

    # Strengthened block check, L4082. The two remaining K' bits are
    # outside K. The value represents 3 equiprobable opposite pairs.
    for y in (0,1):
        def saved(i,j,k,u,v,w):
            if i+j+k < 2:  # At least two outer vertices differ from a=0.
                return 0
            return 3 if u != y or u+y+v+w==2 else 1
        assert prob(6,saved)/3 == F(3,8)

    # L4120-4135. Conditional on crossing both demands, the two common
    # exterior additions have independent tests, each charged once.
    assert prob(5,lambda z,x,y,a,b: x==y!=z and a!=b) == F(1,8)
    for side in (0,1):
        assert prob(6,lambda z,x,y,a,b,t: x==y!=z and a!=b and t==z^side) == F(1,16)
    expected_gains = iter([F(5,8),F(29,48),F(31,48),F(11,16)])
    for u, v in product((1,2),(0,1)):
        gains = []
        # u,v count full permissions at f,g. Evaluate the gain on heads
        # from dropping those obligations and replacing joint purchases.
        # The two basic contacts of f and the basic contact of g have
        # independent tip bits. Repeating one merely correlates equality.
        for fixed in (-1,0,1):
            def heads(z,x,y,a,b,t,r,s):
                f_old = [t,r]
                g_old = f_old[fixed] if fixed>=0 else s
                Fpaid = (x!=z and (a==z or b==z or any(f_old[u:])))
                Gpaid = (y!=z and (a==z or b==z or (g_old and not v)))
                merged = (x==y!=z and a!=b and not any(f_old[u:]) and (v or not g_old))
                return Fpaid+Gpaid-merged
            # g only gets its full waiver on the short sole event on tails.
            old_cost = F(15,32)+F(7,16)
            gain = 2*(old_cost-prob(8,heads)) + 2*F(v,16)
            gain += F(2-u,6)+F(1-v,3)
            assert F(13,16)+gain >= WEIGHT+F(1,12)
            gains.append(gain)
        assert min(gains) == next(expected_gains)

    # L4162-4168. A plain shared short cancellation requires the
    # additional joint activation, not the random full request.
    for parity in outcomes(3):
        def triggered(a,b,t):
            return a!=b and t[0]==a^t[1]
        for target in ((1,0,0),(0,1,0),(1,1,0)):
            def pattern(a,b,p,q,r):
                return tuple(triggered(a,b,t) for t in zip((p,q,r),parity)) == target
            assert prob(5,pattern) == F(1,16)
    for modes in product(("plain","full","tails"),repeat=2):
        funds = {"plain":WEIGHT/8,"full":F(4,16),"tails":F(2,16)}
        credit = sum(funds[m] for m in modes)
        if modes == ("tails","tails"):
            credit += F(2,16)
        assert credit>=F(7,24)
    print("Cut events and simultaneous permission charges passed")


def check_groups():
    # L2239-2333 and 3684-3767. Work in weighted units throughout.
    # Each repeated class has j members. The worst internal cost at j=4
    # occurs with seven incidences or a 4-cycle with two disjoint bonuses.
    def share(j):
        return (1-HALF**j)/2
    credits = []
    for j in range(2,9):
        candidates=[]
        edge_cap=j*j//4
        group=WEIGHT*(F(j,4)-share(j))
        if j<=4:
            candidates.extend((
                group-F(j//2,10),
                group+F(4,32)-F(min(2*edge_cap,7),10),
            ))
            if j==4:
                candidates.append(group+F(8,32)-F(8,10))
        else:
            candidates.append(group+4*(F(j,8)-share(j))-F(2*edge_cap,10))
        credits.append(min(candidates)/j)
    assert min(credits)>=F(1,48)
    assert F(1,3)-F(8,27)>=F(1,48)  # j>=9
    # Eliminate B0 by adding the slack in the unmatched slot inequality.
    # The two branches are h=m+extra or m=h+extra. Test each unit ray.
    def cost(B1,z,p0,m,h,h1,M,L,reserve):
        B0=p0+F(m+h-h1+z-reserve,2)
        U=L+2*M+2*max(m,h)-h
        positive=F(B1,8)+F(p0+m,16)+F(L,32)+F(2*B1-2*z-h1,60)
        # Debit one tenth per incidence. Eliminate the remaining edges
        # inside B using the slot equation, then use the exact M identity.
        max_inc=U+2*B0+3*B1-z-max(h-m,0)-M
        net=positive+F(U,10)+F(11,60)*(B0+B1)-max_inc/10
        return net-(U+B0+B1)/48
    rays=[tuple(int(i==j) for i in range(9)) for j in range(9)]
    rays += [(0,0,0,1,1,0,0,0,0)]
    assert min(cost(*r) for r in rays)>=0
    # L4062-4078,4481-4498. Reconstruct the degree contribution as
    # half the expectation of 3/5 - degree/10 + 2/5 * 1[degree=0].
    for i in range(9):
        B=prob(i,lambda *v: F(3,5)-F(sum(v),10)+F(2,5)*int(not any(v)))/2
        assert B==F(3,10)-F(i,40)+HALF**i/5
        linear=F(9,20)-F(3*i,40)
        assert B>=linear + {0:F(1,20),3:F(1,40)}.get(i,0)
        for j in range(1,4):
            used=B if i else linear
            fee=WEIGHT*(used-HALF**j*B)-F(5*j,24)
            assert fee<= (F(1,24) if i else F(7,120))
    assert WEIGHT*F(9,20)<=F(15,24)
    assert 8*(F(7,120)-F(1,24))<=56*WEIGHT*F(1,20)
    print("Priority class lower bounds", *credits)
    print("Priority margin coefficients", *(cost(*r) for r in rays))

    # L4093-4113, 4479. Preserve 1/8 per retained requester.
    for n in (1,4,5):
        low=F(n+1,48)-F(n+1,3)+2
        assert low<=0 or low**2 <= F(4,2**n)
    assert F(1,8)/3>=F(1,64)
    assert (F(4,3)-2+F(3,4))/4 == F(1,48)
    assert F(1,3)>=F(7,48)
    assert F(3,4*48)==F(1,64)
    for n in (1,2):
        assert F(n,48*(n+1))>=F(1,96)
        assert (F(n,48)+F(1,16))/(n+1)>=F(1,64)
        benefit=4*F(1,8)*(1-F(n,4))
        charge=F(1,8)-F(1,3)+F(1,4)
        assert (F(n,48)+min(benefit/2,benefit-charge))/(n+1)>=F(1,18)

    # L4461-4479. Y* breaks at j=2/3, k=1/2. The l-term compensates
    # its own unit slope. The remaining j-slope beyond 4 is 1/3-1/8.
    for j,k in product(range(5),range(3)):
        value=max(0,1-F(j+2*k,4))+F(max(j-2,0),3)+F(3*k,8)
        assert value >= F(1+j,8)
    for j in range(3):
        P=[0,F(1,6),1]
        before=prob(j,lambda *v:P[2-j+sum(v)])
        assert before-(2-j)*F(3,8)>=F(1,8)
    assert min(HALF+F(1,12)-F(3,8),HALF,F(1,3))>=F(1,8)
    assert HALF+F(1,3)-F(1,4)>=F(3,8)
    assert min(F(1,3)/2,F(1,4)/2,HALF-F(1,4))>=F(1,8)
    for j in (1,2,3):
        assert share(j)<=F(j+1,8)

    # Combine the final rows, including the changed Q intercept at z=0.
    values = (
        (F(1,3),WEIGHT), (F(1,8),F(1,4)), (F(1,48),F(1,48)),
        (F(1,96),-F(1,18)), (F(1,64),-F(1,64)), (F(1,48),0),
        (F(1,6),F(2,3)), (F(1,8),F(2,3)), (F(1,48),0),
        (F(1,24),F(1,6)), (F(1,24),0), (F(1,24),0),
        (F(1,16),F(7,16)-F(1,6)), (F(1,20),F(1,6)),
        (F(1,6),F(2,3)), (F(1,12),F(4,9)),
    )
    # Recover the remaining per-member inputs from the allowed prices.
    # Full and plain inputs below are expected unweighted savings.
    def price(full, plain):
        return 4*full + WEIGHT*plain

    unit = WEIGHT
    rho = F(13,200)
    special = price(F(1,4), HALF)
    repeated = price(HALF-F(15,64), HALF-F(15,64))
    others = min(special, price(F(5,16), HALF), 2, F(13,6)-F(2,6))
    half_plain = price(0, HALF)
    two_regular = price(F(1,8), HALF)
    # Use conservative bounds. Recipient and priority budgets were
    # checked above after any necessary averaging within each group.
    first_surplus = (
        min(special, 2)-unit, 2*rho, F(1,48),
        F(1,96), F(1,64), 2*F(1,4)*(F(3,8)-F(1,3)),
        WEIGHT*(F(1,4)-F(1,8)), 2*F(1,16),
        min(2*F(1,64),F(1,48)),
        F(7,8)+min(HALF,F(3,8)+F(1,6))-unit,
        min(F(13,12)-1, F(1,4)-F(1,6))/2, WEIGHT*F(1,32),
        2*F(1,32), two_regular+2*(1-(1-rho)**2)-unit,
        others-unit, min(repeated-unit, F(1,12)),
    )
    second_price = (
        F(0),unit-2*(F(3,8)-F(1,4)),unit+F(1,48)-F(1,24),
        unit+F(1,18),unit+F(1,64),unit,
        half_plain,half_plain,unit,F(7,8)+F(7,24),unit,unit,
        unit-HALF+F(1,16)+F(1,6),two_regular,price(F(1,8),F(1,8)),
        min(F(11,12),F(13,16)+F(1,8),repeated,F(8,9)),
    )
    assert len(values) == len(first_surplus) == len(second_price)
    tight = []
    for i,(u,v) in enumerate(values, start=4180):
        assert first_surplus[i-4180] >= u
        assert unit-second_price[i-4180] <= v
        assert 56*u-8*v>=1
        if 56*u-8*v==1:
            tight.append(i)
    assert tight == [4182,4184,4189]
    print("Tight nonregular table lines",*tight)


def check_regular():
    # L4224-4232. Maintain the recurrence by imposing zero expected
    # change under uniform degrees. Average over a growing random walk
    # with independent increments in {0,1}.
    N=160
    p=F(13,200)
    r=1-p
    shear=[F(1)]
    for d in range(1,N):
        D=d*(d-1)
        val=(1+D*shear[-1])/(d+1+D)
        assert 1-(d+1)*val+D*(shear[-1]-val)==0
        shear.append(val)
    weights=[F(1)]
    X=[]
    x=[]
    for i in range(N):
        X.append(sum(a*b for a,b in zip(weights,shear))/2)
        x.append(sum(a/(j+1) for j,a in enumerate(weights))/2)
        assert X[i]>=x[i]==(1-HALF**(i+1))/(i+1)
        weights=[(a+b)/2 for a,b in zip([0]+weights,weights+[0])]
    assert shear[8]==F(2785381,13287625)
    # Honor or ignore all incoming requests. Interpolate at m=3,d=1.
    C=[F(2,3),F(1,3),F(1,8)]+[0]*(N-3)
    E=[F(1,6),F(1,8)]+[0]*(N-2)
    for d,m in product(range(4),range(7)):
        first = min(F(m,6),4*X[d]-F(m,3))
        if d==1 and m==3:
            first = min(first,max(F(1,6)+F(2,24),F(3,6)-F(3,2)+4*F(9,32)))
        if d>=2:
            first = min(first, m*(X[d-1]-F(1,3)))
        assert first<=C[d]
        second = min(F(m,24),2*x[d]-F(5*m,24))
        if d>=2:
            second = min(second, m*(x[d-1]/2-F(5,24)))
        assert second<=E[d]
    assert F(41,64)<F(2,3) and F(3,4)<F(5,6)
    assert min(F(7,2)*x[i]-C[i]-F(1,i+1) for i in range(4))>=0
    assert min(F(3,2)*x[i]-E[i]-F(1,2*(i+1)) for i in range(4))>=0

    # L4276-4287, L4386-4391, L4502-4520. Compare 56 times the first
    # surplus plus 8 times the second surplus with the required one unit.
    # Use a single complement probability and charge the earliest center
    # via the mean of the preceding geometric probabilities.
    expected = ((53,2,1),(55,4,4),(30,3,5),(42,0,0),(14,5,5))
    rows=[[] for _ in expected]
    geom=F(0)
    for k in range(N):
        prev=geom
        geom=(k*geom+p*r**k)/(k+1)
        activated=(k+1)*geom
        assert activated==1-r**(k+1)
        first=2*(activated-5*p-geom)
        type2=2*(activated-3*p)
        base=first+2*p
        receiver=2*(activated-5*p-prev-p*r**k)
        for i in range(k+1):
            j=k-i
            H=X[i]+X[j]
            T=x[i]+x[j]
            cf=C[i]+C[j]
            ct=E[i]+E[j]

            def check(row,det,heads,tails,charged=0,late=0):
                raw=det-WEIGHT
                u=raw+(heads+tails)/2-charged
                v=-raw-tails/2+late
                net=64*raw+28*heads+32*tails-56*charged-8*late
                assert u>0 and net==56*u-8*v>=1, (row,i,j)
                rows[row].append(((1+8*v)/u,i,j))

            if j<=2:
                check(0,first,2*(H+X[j]),2*(T+x[j]),C[j],E[j])
            bonus=max(F(0), 2-k*shear[8])/32
            check(1,type2,2*H+bonus,2*T+x[k])
            check(2,base,2*(H+X[j]),2*(T+x[j]),C[j],E[j])
            check(3,first,4*H,3*T,cf,ct)
            if k:
                check(4,receiver,4*H,4*T,cf,ct)
    assert sum(map(len, rows)) == 51996
    for data, want in zip(rows,expected):
        val,i,j=max(data)
        assert (ceil(val),i,j)==want
        print("Regular degree pairs",len(data),"ceiling",ceil(val),"at",i,j)
    # For k >= 160 the geometric factor is at most 1/k^2 by induction.
    assert r**N*N*N<1 and r*(N+1)**2<N*N
    eta=2-10*p-WEIGHT
    assert eta==F(1,60)
    assert 56*eta-8*(-eta+F(6,N*N))>=1


def combine():
    # L3344,4530-4535. Verify on the basis n,t,s,d,r,D,b,F,P.
    for i in range(9):
        n,t,s,d,r,D,b,H,P = (F(i==j) for j in range(9))
        a=n-s-d
        B=3*a+F(5,2)*s
        R=18*n-F(22,3)*t
        R0=R-6*d-2*r
        sigma=2*b+4*H+WEIGHT*P-WEIGHT*s
        assert R0-sigma==(
            2*(3*s+a+D+6*d-b-t)+4*(B-(D+r)/2-H-t)+WEIGHT*(B-P-t)
        )
        assert (
            F(1411,10)*R-F(11,5)*(380*d+128*r)-n
            ==F(11,5)*(64*R0-s+2*n+s+4*d-t)
        )
    assert (18-F(10,1411))*F(3,22)==F(3462,1411)
    assert 27-11*F(3462,1411)==F(15,1411)
    print("Final coefficient", F(3462,1411))


if __name__ == "__main__":
    check_exchanges()
    check_events()
    check_groups()
    check_regular()
    combine()
    print("PASS")
