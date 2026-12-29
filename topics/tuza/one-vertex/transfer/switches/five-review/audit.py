"""Independent girth-five boundary checks. Python 3.10+."""
from collections import defaultdict
from functools import cache
from itertools import combinations

def edges(w):
    return frozenset(''.join(e) for e in combinations(sorted(w), 2))

def triangles(g):
    return {''.join(t) for t in combinations(sorted(set(''.join(g))), 3) if edges(t)<=g}

def rank(g):
    # A packing skips every triangle on a chosen edge or takes exactly one.
    @cache
    def f(ts):
        if not ts:
            return 0
        uses = defaultdict(set)
        for t in ts:
            for e in edges(t):
                uses[e].add(t)
        group = max(uses.values(), key=len)
        if len(group)==1:
            return len(ts)
        return max([f(ts-group)] + [1+f(ts-set().union(*(uses[e] for e in edges(t)))) for t in group])
    return f(frozenset(triangles(g)))

def check(pattern, mixed=False):
    p = 'acT abP afQ bdQ ceV deT ahS cjW akY clZ'.split()
    extra = 'fT PS PY VW VZ'.split()
    if pattern == 'ac':
        p.extend(['aiU','cmU'])
    if pattern:
        extra.append('TU')
        extra.extend(h+'U' for h in pattern)
    if mixed:
        p.extend('gnT goU gpA gqB'.split())
        extra.extend('nU TA TB'.split())
    q = len(p)
    heads = {h for s in p for h in s[:2]}
    packed = frozenset().union(*(edges(s) for s in p))
    assert len(packed)==3*q
    F = packed.union(*map(edges,extra))
    M = {'TU'} if pattern else set()
    G = F|{''.join(sorted([h,'x'])) for h in heads}
    K = G-M
    assert packed <= F-M
    nums = tuple(rank(g) for g in (F, F-M, K, G))
    assert nums[:3] == (q,q,q), (pattern,mixed,nums)
    assert nums[3] == q+bool(pattern)
    H = {e for e in F if set(e)<=heads}
    assert {'ab','bd','de','ce','ac'}<=H
    assert not triangles(H)
    N = {u:{v for v in heads-{u} if edges(u+v)<=H} for u in heads}
    assert all(len(N[u]&N[w])<2 for u,w in combinations(heads,2))
    arcs = defaultdict(set)
    contacts = {}
    for t in triangles(F):
        label = ''.join(v for v in t if v not in heads)
        if len(label)==2:
            h, = set(t)&heads
            contacts[t] = (label, {v+h for v in label})
        else:
            assert len(label)==1
            own, = (s for s in p if set(s[:2])==set(t)&heads)
            for h in own[:2]:
                arcs[own[-1]+h].add(label+h)
    labels = defaultdict(set)
    direct = defaultdict(set)
    for label, ls in contacts.values():
        if label in M:
            continue
        for u in ls:
            direct[u].add(label)
        todo = list(ls)
        while todo:
            v = todo.pop()
            if label in labels[v]:
                continue
            labels[v].add(label)
            todo.extend(arcs[v])
    assert set(labels)<=packed
    assert labels['Ta']=={'PS','PY'} and labels['Tc']=={'VW','VZ'}
    thick = {v for v in labels if len(labels[v])>=2}
    legs = {s:{s[-1]+h for h in s[:2]} for s in p}
    doubles = {s for s in p if legs[s]<=thick}
    assert doubles == {'acT'}
    for a,b,t in p:
        for h,k in [(a,b),(b,a)]:
            for label in direct[t+h]:
                assert labels[t+k] <= {label}
    removed = {t for t,(_,ls) in contacts.items() if ls&legs['acT']}
    assert removed=={'TU'+h for h in pattern}
    if mixed:
        assert {'TUg','TUn'} <= contacts.keys()-removed
        assert 'Tg' in thick and 'Tn' not in thick and 'Un' not in packed
        assert direct['Tg']=={'AT','BT'}
        assert legs['gnT'] & thick == {'Tg'}
    hlist=sorted({v[1] for v in thick})
    for mask in range(1<<len(hlist)):
        Y = {v for j,v in enumerate(hlist) if mask>>j&1}
        pay = {''.join(sorted(h+'x')) for h in Y}
        for s in p:
            paid = {v for v in legs[s]&thick if v[1] in Y}
            pay |= paid or set(edges(s[:2]))
            if s in doubles and len(paid)<2:
                pay |= M
        assert all(edges(t)&pay for t in triangles(G) if t in removed or t not in contacts)
        # These examples can afford all remaining labels.
        pay.update(label for t,(label,_) in contacts.items() if t not in removed)
        assert all(edges(t)&pay for t in triangles(G)) and len(pay)<=2*q
    print(pattern or 'none', 'mixed' if mixed else 'basic', nums,
          'matching choices removed/retained', len(removed),
          sum(l in M for t,(l,_) in contacts.items() if t not in removed),
          'switch sets', 1<<len(hlist))

if __name__=='__main__':
    for w in ('','a','c','ac'):
        check(w)
    check('ac',True)

def four_cycle():
    for pp,xx,propagates in [
        ('abR ahS acQ bdT cdV','RS RQ',False),
        ('abR ahS aiQ acP bdT cdV','RS RQ TV',False),
        ('abR ahS aiQ acT bdT cdV','RS RQ TV',True),
    ]:
        p = pp.split()
        H = {a for t in p for a in t[:2]}
        packed = set().union(*(edges(t) for t in p))
        assert len(packed)==3*len(p)
        F = packed.union(*map(edges,xx.split()))
        K = F|{h+'x' for h in H}
        base = {e for e in F if set(e)<=H}
        assert {'ab','bd','cd','ac'}<=base and not triangles(base)
        assert rank(F)==rank(K)==len(p)
        assert edges('aRS')<=F and edges('aRQ')<=F
        alts = {t for t in triangles(F) if set('ab')<=set(t)}-{'Rab'}
        assert alts==({'Tab'} if propagates else set())
        if propagates:
            assert 'acT' in p and edges('cTV')<=F
        pay = base|set().union(*map(edges,xx.split()))
        assert len(pay)<=2*len(p) and all(edges(t)&pay for t in triangles(K))
        print('C4',pp,'rank',len(p),'dense propagation',bool(alts))

if __name__=='__main__':
    four_cycle()
