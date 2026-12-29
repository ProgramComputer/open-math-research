"""Independent check of the path examples. Python 3.10+, assertions enabled."""
from functools import lru_cache
from itertools import combinations

assert __debug__

def edges(V):
    return {''.join(sorted(e)) for e in combinations(V, 2)}

def triangles(F):
    vertices = sorted(set(''.join(F)))
    return {''.join(t) for t in combinations(vertices, 3) if edges(t)<=F}

def maximum_packing(T):
    """Branch on a shared graph edge."""
    T = sorted(T)
    use = {}
    for i,t in enumerate(T):
        for e in edges(t):
            use[e] = use.get(e,0) | (1<<i)
    adjacent = [0] * len(T)
    for i,t in enumerate(T):
        for e in edges(t):
            adjacent[i] |= use[e]

    def bits(s):
        while s:
            m = s & -s
            yield m.bit_length()-1
            s ^= m

    @lru_cache(None)
    def solve(s):
        if not s:
            return 0
        # Every packing splits across components with disjoint edge sets.
        seen = todo = s & -s
        while todo:
            more = 0
            for i in bits(todo):
                more |= adjacent[i]
            todo = (more & s) & ~seen
            seen |= todo
        if seen!=s:
            return solve(seen)+solve(s^seen)
        if seen.bit_count()==1:
            return 1
        # Choose the graph edge belonging to most still possible triangles.
        # Leave that edge unused, or pack one of the triangles on it.
        group = max((v&s for v in use.values()), key=int.bit_count)
        return max(solve(s^group), 1+max(solve(s&~adjacent[i]) for i in bits(group)))
    return solve((1<<len(T))-1)

def combine(*inputs):
    return tuple(' '.join(row) for row in zip(*inputs))
A=('asA atB auC avD awE bsF btG buH bvI bwJ',
   'AB BC CD DE EA FG GH HI IJ JF', 'AF BG CH DI EJ')
B=('dfK dgL dhM diN djO efP egQ ehR eiS ejT',
   'KL LM MN NO OK PQ QR RS ST TP', 'KP LQ MR NS OT')
C=('akU dsU kyW dhV hyX','UV WX','UW VX')
D=('dlK esK ltM eqL qtN','KL MN','KM LN')
E=('ejO fsO jnQ fiP inR','OP QR','OQ PR')
Z=combine(('abR bjP acV adS bdT ceW bfA jgB ahC ehD fyE gyF fzI gzJ',
           'RS PT VW AE EI BJ FJ CD','AR BP CV DW EF IJ'),
          ('ikS kyL dyM idK ilN imO inQ pdU plX pmY pnZ',
           'LM KN NO OQ QK UX XY YZ ZU','SL TM KU NX OY QZ'))
MARK=combine(A,C,('pfK pgL poM piN pjO efP egQ eoR eiS ejT',*B[1:]),
             ('dcY cpZ psY dfZ','YZ',''))
CASES={
    'chain': (combine(A,C,D,E),''),
    'free': (combine(A,C,('dlK ltM tqN eqL','MN','KM LN')),'sK'),
    'isolated': (combine(A,C,('dlK ltM tqN eqL esK','MN','KM LN')),''),
    'joint': (combine(A,('ftK fjL fnM fiN frO gtP gjQ gnR giS grT',*B[1:]),
                       ('akU dsU kyW flV dtV lyX','UV WX','UW VX')),''),
    'overlap': (combine(A,B,('akU dlV dsU afV kyW lzX ynZ zoZ','UV WZ XZ','UW VX ZY')),''),
    'marks': (combine(A,B,('acU cdV dsU afV','UV','')),''),
    'shared heads': (('abR bcP acV adS bdT ceW bfA cgB ahC ehD fyE gyF fzI gzJ',
                   'RS PT VW AE EI BJ FJ CD','ST AR BP CV DW EF IJ'),''),
    'displaced head': (Z,''),
    'active request': (combine(A,('akU dsU jyW ahV lyX','UV WX','UW VX')),''),
    'displaced mark': (MARK,''),
    'internal mark': (combine(MARK,('dl0 es0 lt2 eq1 qt3','01 23','02 13')),''),
    'provisional ad': (combine(Z,('al0 do0 lt2 tq3 eq1','23','02 13')),''),
    'free ad': (combine(Z,('al0 lt2 tq3 eq1','23 01','02 13')),'d0'),
    'permanent ad': (combine(Z,('al0 do0 lt2 tq3 oq1','23 01','02 13')),''),
}

def norm(z):
    return ''.join(sorted(z))

def check(tag,data,extra):
    N = data[0].split()
    O,M,L = ({norm(z) for z in row.split()} for row in (*data[1:],extra))
    U = set(''.join(n[:2] for n in N))
    tips = set(n[2] for n in N)
    end = set(''.join(M))
    assert not (tips&U or end&U or M&O) and len(end)==2*len(M)
    packed = set().union(*(edges(n) for n in N))
    assert len(packed)==3*len(N) and not packed&M
    F = packed|O|M|L
    assert 'x' not in set(''.join(F))
    assert O=={e for e in F-M if not set(e)&U}
    X = {norm(u+'x') for u in U}
    T = triangles(F)
    ranks = [maximum_packing(t) for t in (T,triangles(F-M),triangles((F-M)|X))]
    assert ranks == [len(N)]*3
    native = {norm(n[:2]):n[2] for n in N}
    assert edges(U)&F == set(native)
    arrows = {}
    for a,b,P in N:
        directions = []
        for h,j in [(a,b),(b,a)]:
            labels = {e for e in O if P in e and norm(e+h) in T}
            arrows[h,j] = labels
            directions.append(bool(labels))
        if P in end:
            assert sum(directions)<=1
    for (a,b),labels in arrows.items():
        for (c,d),more in arrows.items():
            if b==d and a!=c and norm(a+c) in native and labels and more and len(labels|more)>1:
                tip = native[norm(a+c)]
                assert tip in end and {u for u in U if norm(u+tip) in F}=={a,c}
            if a==c and b!=d and norm(b+d) in native:
                P,Q = native[norm(a+b)],native[norm(c+d)]
                if P in end and Q in end and norm(P+Q) in O:
                    assert norm(a+native[norm(b+d)]) not in F
    print(tag, 'triangles', len(T), 'ranks', *ranks, flush=True)


def provisional():
    """Check both sides of the final bipartite edge in the most delicate case."""
    (natives,ordinary,matching),extra=CASES['provisional ad']
    assert not extra
    N = natives.split()
    M,O = ({norm(e) for e in row.split()} for row in (matching,ordinary))
    F = set().union(*(edges(n) for n in N)) | M | O
    U = set(''.join(n[:2] for n in N))
    X = {norm('x'+u) for u in U}
    TT = triangles(F|X)
    def words(s):
        return {norm(z) for z in s.split()}
    designated = words('bAR jBP aCV eDW yEF zIJ dKU kLS dMT lNX mOY nQZ l02')
    retained = words('do0 eq1 qt3')
    rows = words('aRS bPT cVW hCD yLM fEI gFJ iKQ iNO pUZ pXY')
    prior = designated | retained | rows | words('idS')
    assert len(prior)==28 and prior<=triangles(F)
    # The alternate ad0 cannot be used with abd. The provisional
    # displacement is omitted and do0 retained in the comparison.
    assert words('ad0 abd')<=triangles(F)
    assert edges('ad0')&edges('abd')=={'ad'}
    compare = prior|{'abd'}
    assert len(set().union(*(edges(t) for t in compare)))==3*len(compare)
    bases = {norm(n[:2]) for n in N}
    rvc = words('hC fE gJ iK yL iO bP aR pU cV pY')
    base = bases | M | {'3t'} | rvc
    assert base<=F|X and all(edges(t)&base for t in TT)
    spokes = {norm('x'+z) for z in 'abcfghipy'}
    paid = words('fA gB hC hD fE gF fI gJ iK yL yM iN iO bP iQ aR aS iS bT pU cV cW pX pY pZ t3')
    common = M | spokes | words('al id do eq ik lt qt') | paid
    for choice,payment,unpaid in [('right','a0',{'abd'}),('left','ad',set())]:
        spoke = common | {norm(payment)}
        H = bases-spoke
        assert spoke<=F|X and triangles(H)==unpaid=={t for t in TT if not (edges(t)&spoke)}
        assert not any(edges(t)&H for t in prior)
        spoke |= {'ab'} if unpaid else set()
        assert all(edges(t)&spoke for t in TT)
        packs = len(prior)+len(unpaid)
        assert packs<=len(N) and len(spoke)+len(base)<=4*len(N)-len(unpaid)
        print(choice,'head triangles',len(unpaid),'packing',packs,'covers',len(spoke),len(base))

if __name__=='__main__':
    for tag,case in CASES.items():
        check(tag,*case)
    provisional()
