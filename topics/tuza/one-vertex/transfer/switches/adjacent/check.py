"""Exact tests for family.md. Python >=3.10 with assertions enabled."""
from collections import defaultdict
from itertools import combinations, product

def edge(a, b):
    assert a != b
    return tuple(sorted((a,b)))

def edges(t):
    return {edge(a,b) for a,b in combinations(t,2)}

def example(n):
    owners = [tuple(s) for s in
              'abD bcF bgA bhC biG bjH cdI deJ dkC dlE dmK dnL efM faN foE fpA fqO frP asA ctC euE'.split()]
    ordinary = {edge(*s) for s in 'DA FC GA HC IC JE KC LE ME NA OE PA'.split()}
    matching = {edge(*s) for s in 'DF IJ MN AC'.split()}
    rows = set()
    module_tips = set()
    for i in range(n):
        for a in range(6):
            head = f'u{i}_{a}' if a else 'a'
            rows.add(head)
            tips = []
            for b in range(6):
                if a == b: continue
                col = f'v{i}_{min(a,b)}_{max(a,b)}'
                tip = f'R{i}_{a}_{b}'
                owners.append((head,col,tip))
                module_tips.add(tip)
                tips.append(tip)
                matching.add(edge(tip,f'R{i}_{b}_{a}'))
            ordinary.update(edge(u,v) for u,v in zip(tips,tips[1:]+tips[:1]))
    return owners,ordinary,matching,rows,module_tips

def triangles(G):
    adj=defaultdict(set)
    for u,v in G:
        adj[u].add(v)
        adj[v].add(u)
    return {(u,v,w) for u,v in G for w in adj[u]&adj[v] if v<w}

def components(V,E):
    adj=defaultdict(set)
    for a,b in E:
        adj[a].add(b)
        adj[b].add(a)
    remaining=set(V)
    while remaining:
        root=remaining.pop()
        comp={root}
        stack=[root]
        while stack:
            u=stack.pop()
            for v in adj[u]&remaining:
                comp.add(v)
                stack.append(v)
                remaining.remove(v)
        yield comp

def verify(n):
    owners,O,M,rows,module_tips=example(n)
    q=len(owners)
    H={v for a,b,_ in owners for v in (a,b)}
    U={t for _,_,t in owners}
    assert H.isdisjoint(U)
    B={edge(a,b) for a,b,_ in owners}
    L={(a,t) for i,j,t in owners for a in (i,j)}
    assert len(B)==q and len(L)==2*q
    assert len(set().union(*M))==2*len(M)
    G=B|O|M|{edge(*leg) for leg in L}
    star={edge(h,'x') for h in H}
    F=triangles(G)
    K=triangles((G-M)|star)
    alltri=triangles(G|star)
    assert all(len(set(t)&H) in (1,2) for t in F)
    # Direct rank check in F. Every triangle uses exactly two packed legs.
    assert all(len(edges(t)&{edge(*leg) for leg in L})==2 for t in F)
    # Check girth on heads by BFS to depth two from each edge's roots.
    adj=defaultdict(set)
    for a,b in B:
        adj[a].add(b); adj[b].add(a)
    def side(a,b):
        return {a}|(adj[a]-{b})|set().union(*(adj[d] for d in adj[a]-{b}))
    assert all(side(a,b).isdisjoint(side(b,a)) for a,b in B)
    C=defaultdict(set)
    for t in F:
        if len(set(t)&H)==1:
            a,=set(t)&H
            C[edge(*(set(t)-H))].add(a)
    assert set(C)==O|M
    K0=[t for t in K if set(t)<=set('abcdefghijklmnopqrstuxABCDEFGHIJKLMNOP')]
    assert len(K0)==66
    # Charge each core contact in K to its two competing bases.
    corebase={edge(a,b) for a,b,t in owners[:21]}
    choices={b:[t for t in K0 if b in edges(t)] for b in corebase}
    debts={}
    for t in K0:
        if edges(t)&corebase:continue
        debt={b for b,opts in choices.items() if all('x' in w or edges(t)&edges(w) for w in opts)}
        assert len(debt)==2
        for u,v in product(*(choices[b] for b in debt)):
            assert (edges(t)&edges(u)) or (edges(t)&edges(v)) or (edges(u)&edges(v))
        debts[t]=debt
    assert len(debts)==18
    for t,w in combinations(debts,2):
        if debts[t]&debts[w]:assert edges(t)&edges(w)
    # Verify the extra rows have exactly their five bases and five row contacts.
    for i in range(n):
        for a in range(6):
            head=f'u{i}_{a}' if a else 'a'
            ts={f'R{i}_{a}_{j}' for j in range(6) if j!=a}
            assert len(ts)==5 and all((head,t) in L for t in ts)
            hit=[t for t in K if head in t and set(t)&ts]
            assert len(hit)==10 and sum(len(set(t)&ts)==2 for t in hit)==5
    assert len(K)==66+90*n and len(F)==49+75*n
    # Propagation, roles and all switchable bases.
    baseowner={edge(a,b):t for a,b,t in owners}
    own={(h,t):i for i,(a,b,t) in enumerate(owners) for h in (a,b)}
    arc=defaultdict(set)
    for t in F:
        if len(set(t)&H)==2:
            a,b=sorted(set(t)&H)
            w,=set(t)-H
            source=baseowner[a,b]
            if source!=w:
                for h in (a,b):arc[h,source].add((h,w))
    marked=defaultdict(set)
    for l in O:
        for h in C[l]:
            for t in l:marked[h,t].add(l)
    while True:
        size=sum(map(len,marked.values()))
        for u in arc:
            for v in arc[u]:marked[v]|=marked[u]
        if size==sum(map(len,marked.values())):break
    assert all((h,t) in own for h,t in marked)
    for a,b,t in owners:
        if marked[a,t] and marked[b,t]:
            assert len(marked[a,t]|marked[b,t])==1
    thick={l for l in L if len(marked[l])>=2}
    thin=set(range(q))-{own[l] for l in thick}
    assert len(thick)==9+30*n and len(thin)==12
    vertices={x for l in thick for x in l}
    big,=[c for c in components(vertices,thick) if 'a' in c]
    assert sum(h in big for h,_ in thick)==len(big)==9+5*n
    assert all(len(c)==6 for c in components(vertices,thick) if 'a' not in c)
    # The following constructs a cover and a lower-bound witness after grouping.
    Y=big&H
    selected=Y|rows
    cover={edge('x',h) for h in selected}
    for a,b,t in owners:
        paid=[edge(h,t) for h in (a,b) if (h,t) in thick and h in selected]
        cover.update(paid or [edge(a,b)])
    cover.update(M)
    assert all(edges(t)&cover for t in alltri)
    assert len(cover)==31+50*n<=2*q
    # Construct the incidence trees, enumerate gains from actual contacts in
    # the core, identify singleton gains in the attached modules.
    def classify(tags):
        V={*thin}
        E=set()
        contacts={}
        for label,heads in C.items():
            cs=[]
            for h in heads:
                legs={(h,t) for t in label}
                if any(g in tags and (g,t) in thick for g,t in legs):continue
                touched={own[l] for l in legs}&thin
                tag={h} if legs&thick else set()
                cs.append((legs,touched,tag))
                E.update((i,label) for i in touched)
            if cs:V.add(label);contacts[label]=cs
        result=[]
        for c in components(V,E):
            labels=sorted(c-thin)
            ids=c&thin
            if len(labels)<=len(ids):continue
            assert len(labels)==len(ids)+1
            gains=[]
            # Small trees only. Check all possible nonempty subsets on labels.
            for size in range(1,len(labels)+1):
                for group in combinations(labels,size):
                    for picked in product(*(contacts[l] for l in group)):
                        used=[i for _,touched,_ in picked for i in touched]
                        if len(set(used))!=len(picked)-1 or len(used)!=2*len(set(used)):
                            continue
                        if len({l for legs,_,_ in picked for l in legs if own[l] in thin})!=len(used):continue
                        alllegs=set().union(*(legs for legs,_,_ in picked))
                        assert len(alllegs)==2*len(picked)
                        gains.append(frozenset().union(*(tag for _,_,tag in picked)))
            assert len(gains)==1
            result.append(gains[0])
        return result
    before=classify(set())
    after=classify(Y)
    assert {x for x in before if len(x)==2}=={frozenset(z) for z in ('ac','ce','ea')}
    assert before.count(frozenset('b'))==1
    assert all(len(x)<=1 for x in after)
    assert len(after)==40*n and after.count(frozenset())==15*n
    assert set().union(*after)==rows-Y
    if n==0:
        assert len(before)==4
        assert max(len(z) for k in range(5) for z in combinations(before,k)
                   if all(u.isdisjoint(v) for u,v in combinations(z,2)))==2
        assert min(len(z)+sum(not set(z)&e for e in before)
                   for k in range(5) for z in combinations('abce',k))==3
    print('modules',n,'q',q,'triangles F K',len(F),len(K),'thick',len(thick),
          'thin',len(thin),'cover',len(cover),'base excess >=',3*n-21)
if __name__=='__main__':
    for r in (0,1,8,16):verify(r)
