"""Standalone checks of local.md examples. Python 3.10+, assertions enabled."""
from itertools import combinations

assert __debug__


def edges(t):
    return {''.join(p) for p in combinations(sorted(t), 2)}


def tris(E):
    V = sorted(set(''.join(E)))
    return {''.join(t) for t in combinations(V, 3) if edges(t) <= E}


def words(s):
    return {''.join(sorted(w)) for w in s.split()}


def graph(N, O, M, extra=''):
    N, O, M = map(words, (N, O, M))
    tips = set(''.join(M))
    bases = set(''.join(N))
    heads = {h for h in bases if h.islower()}
    assert len(tips) == 2*len(M) and all(t.isupper() for t in O|M)
    assert all(len(heads.intersection(n)) == 2 for n in N)
    E = set.union(*(edges(t) for t in N))
    assert len(E) == 3*len(N)
    F, X = E|O|M|words(extra), {h+'x' for h in heads}
    assert not tris({e for e in F if e.islower()})
    return N, M, F, X


def rank(N, T):
    """Enumerate choices of non-native triangles. Price a native owner
    once, the first time a choice makes that owner incompatible.

    A state records unavailable future triangles and owners already lost
    that occur in some future triangle. Equal states retain only the
    greatest current gain over the all-native packing.
    """
    assert N <= T
    native = sorted(N)
    opts = T - N
    hit = {t:sum(1<<i for i,n in enumerate(native) if edges(t)&edges(n))
           for t in opts}
    conflicts = {t:{s for s in opts if edges(t)&edges(s)} for t in opts}
    # Visit related triangles consecutively to limit the state count.
    pending = set(opts)
    order = []
    old = set()
    while pending:
        def cost(t):
            seen = old | edges(t)
            return (len(edges(t)-old), len(conflicts[t]&pending), t)
        t = min(pending,key=cost)
        order.append(t)
        old.update(edges(t))
        for i,n in enumerate(native):
            if hit[t] >> i & 1:
                old.update(edges(n))
        pending.remove(t)
    future = [0]*(len(order)+1)
    for j in reversed(range(len(order))):
        future[j] = future[j+1] | hit[order[j]]
    table = {(0,0):0}
    for j,t in enumerate(order):
        ban = sum(1<<i for i,s in enumerate(order) if s in conflicts[t] and i>j)
        later = ~((2<<j)-1)
        new = {}
        for (forbid, lost),gain in table.items():
            key = (forbid & later, lost & future[j+1])
            new[key] = max(gain, new.get(key,-len(N)))
            if forbid >> j & 1:
                continue
            key = ((forbid & later)|ban, (lost|hit[t]) & future[j+1])
            gain2 = gain+1-(hit[t]&~lost).bit_count()
            new[key] = max(gain2, new.get(key,-len(N)))
        table = new
    assert len(table) == 1
    return len(N)+table[0,0]


def audit(name, data):
    N,M,F,X=graph(*data)
    allT = tris(F|X)
    ranks = tuple(rank(N,tris(E)) for E in (F,F-M,(F-M)|X))
    assert ranks==(len(N),)*3
    active = set()
    for t in tris(F-M):
        if sum(v.islower() for v in t)==1:
            active |= {e for e in edges(t) if not e.isupper()}
    tips = set(''.join(M))
    double = {n for n in N if len(edges(n)&active)==2}
    ne = sum(bool(set(n)&tips) for n in double)
    print(name,'ranks',*ranks,'double exposed/other',ne,len(double)-ne,flush=True)
    return N,M,F,X,allT,active


def pair(rows, cols, start):
    blocks = [''.join(chr(ord(start)+i+5*j) for i in range(5)) for j in range(2)]
    n = [r+c+t for r,s in zip(rows,blocks) for c,t in zip(cols,s)]
    o = [s[i-1]+s[i] for s in blocks for i in range(5)]
    m = [''.join(t) for t in zip(*blocks)]
    return [' '.join(w)+' ' for w in (n,o,m)]


n,o,m = pair('ab','stuvw','A')
b,u,v = pair('de','fghij','K')
small = [n+'akU dsU kyW ytZ srK sjL',o+'WZ KL',m+'UW']
delayed = [small[0]+' wzM wgN zhN',small[1]+' MN',small[2]+' ZP']
idle = [delayed[0].replace('ytZ ',''),delayed[1].replace('WZ ',''),small[2]]
marks = [n+b+'acU cdV dsU afV',o+u+'UV',m+v]
cross = [n+b+'akU dlV dsU afV kyW lzX ynZ zoZ',o+u+'UV WZ XZ',m+v+'UW VX ZY']

if __name__=='__main__':
    for name in ['small','delayed','idle','marks','cross']:
        audit(name,globals()[name])


def witnesses(name, data, chains):
    N,M,F,X=graph(*data)
    old = tris(F)
    allT = tris(F|X)
    bases = {e for e in F if e.islower()}
    roots = {t for t in N if t[0] in ''.join(s for r,s in chains)}
    root_bases = set.union(*(edges(t)&bases for t in roots))
    rows = {t[0]+r for r,s in chains for t in roots if t[0] in s}
    spokes = {r+'x' for r,s in chains}
    W = {t for t in old if edges(t)&M}
    assert len(W)==len(M)
    blocked = {n for n in N if any(edges(n)&edges(t) for t in W)}
    def ispack(A, size):
        return A <= old and len(A)==size and len(set.union(*map(edges,A)))==3*size
    def cover(B, size):
        return B<=F|X and len(B)==size and all(edges(t)&B for t in allT)
    match = set()
    covers = [set()]
    for r,s in chains:
        match |= {s[i]+s[i+1]+r for i in (0,2)}
        opts = [set(c) for c in combinations([a+r for a in s],3)
                if all(s[i-1]+r in c or s[i]+r in c for i in range(5))]
        assert len(opts)==5
        covers = [u|v for u in covers for v in opts]
    if name=='small':
        assert blocked==roots|words('akU kyW')
        allowed = words('yZ sK sL')
        comp = (N-blocked-words('dsU')) | W | words('asU') | match
        assert ispack(comp,14)
        first = (bases-root_bases)|M|rows|spokes|allowed
        assert all(cover(first|{e},28) for e in words('as aU'))
        second = bases|M|allowed
        assert all(cover(second|c,31) for c in covers)
        print('small comparison',len(comp),'spoke 2 x 28, base',len(covers),'x 31')
    else:
        assert blocked==roots
        assert {t for t in old-N-W if len(set(t)&set('UV'))==1} == words('asU dfV acV cdU')
        req = words('aU dV')
        other = words('dU aV')
        unpaid = {t for t in old-N-W if 'U' in t and 'V' in t and not edges(t)&(req|other)}
        assert unpaid==words('cUV')
        comp = (N-blocked) | W | match
        assert ispack(comp,22)
        first = (bases-root_bases)|M|rows|spokes|other|words('UV as df')
        assert cover(first,43)
        second = bases|M|other|words('UV')
        assert all(cover(second|c,49) for c in covers)
        print('marks comparison',len(comp),'spoke 43, base',len(covers),'x 49')


if __name__=='__main__':
    chains = [('a','ABCDE'),('b','FGHIJ')]
    witnesses('small',small,chains)
    witnesses('marks',marks,chains+[('d','KLMNO'),('e','PQRST')])
