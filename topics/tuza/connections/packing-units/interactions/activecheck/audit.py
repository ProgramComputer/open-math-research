"""Run as python3 audit.py graph9.g6. Does not use code from the proposed proof."""
import sys
from itertools import combinations
from collections import Counter, defaultdict
counts = Counter()
def remove_bit(i):
    while i:
        b=i&-i
        yield b
        i-=b
def first(choices):
    return choices & -choices
def analyse(ts,pack,blue,edges):
    k=len(pack)
    counts['maximum packings'] += 1
    covered=0
    apex={}
    heads={}
    pair={}
    tips=defaultdict(set)
    a=0
    owners={e:t for t in pack for e in remove_bit(t)}
    for s in ts:
        base=s&blue
        if base.bit_count()==1:
            tips[base].update(set().union(*(edges[e] for e in remove_bit(s)))-edges[base])
    for t in pack:
        bases=[e for e in remove_bit(t) if e in tips]
        if not bases:
            covered |= t
            continue
        [base] = bases
        a+=1
        covered |= base
        i,j=remove_bit(t-base)
        pair[i],pair[j]=j,i
        for leg in i,j:
            [apex[leg]]=edges[leg]-edges[base]
            [heads[leg]]=edges[leg]&edges[base]
    if k==a and k:
        counts['fully active nonempty']+=1
    adj=defaultdict(set)
    red=Counter()
    outgoing=[]
    for s in ts:
        if s&covered: continue
        legs=list(remove_bit(s&blue))
        assert len(legs)>=2 and len({owners[e] for e in legs})==len(legs)
        [(i,j)]=[(i,j) for i,j in combinations(legs,2) if heads[i]==heads[j]]
        connector=s-i-j
        assert edges[connector] == {apex[i],apex[j]}
        assert len(tips[owners[i]-i-pair[i]])==1 and tips[owners[i]-i-pair[i]]==tips[owners[j]-j-pair[j]]
        assert j not in adj[i]
        adj[i].add(j)
        adj[j].add(i)
        if connector&blue:
            counts['blue connector']+=1
            outgoing.append(i if apex[connector]==apex[i] else j)
        else:
            counts['red connector']+=1
            red.update((i,j))
    for e in pair:
        if adj[pair[e]]:
            assert red[e]<=1
            if adj[e]: assert red[e]+red[pair[e]]<=1
            if adj[e]:
                counts['both legs nonisolated / leg']+=1
    for e in outgoing:
        if adj[pair[e]]:
            counts['outgoing with both legs nonisolated']+=1
            raise AssertionError("Both nonisolated, an outgoing connector")
    marks = set(red) | set(outgoing)
    assert all(pair[e] not in marks for e in marks)
    assert all(any(e in marks for e in remove_bit(t)) or t&covered for t in ts)
    assert not any(len(tips[owners[e]-e-pair[e]])>1 for e in marks)
    assert (covered|sum(marks)).bit_count()<=3*k-a-sum(len(t)>1 for t in tips.values())
    left={e for e in pair if adj[e] and adj[pair[e]]}
    for e in pair:
        if adj[e] and e not in left: covered|=e
    if left and any(f in left for e in left for f in adj[e]): counts['matching not empty']+=1
    while left:
        part=[set(),set()]
        root=next(iter(left))
        todo=[(root,0,0)]
        while todo:
            e,p,c=todo.pop()
            assert e in left
            left.remove(e); part[c].add(e)
            for f in adj[e]:
                if adj[pair[f]] and f!=p: todo.append((f,e,1-c))
        covered|=sum(min(part,key=len))
    r=sum(len(t)>1 for t in tips.values())
    assert covered.bit_count()<=3*k-a-r
    assert all((t&covered).bit_count() <= 2 for t in pack if any(e in tips for e in remove_bit(t)))
    assert all(t&covered for t in ts)
def allpack(ts,p=(),blue=0):
    if not ts: yield p,blue
    else:
        for i,t in enumerate(ts):
            yield from allpack([s for s in ts[i+1:] if not s&t],p+(t,),blue|t)
def run(n,G,edges,triangles,ks):
    counts['graphs']+=1
    if any(s&G==s for s in ks): return
    counts['K4 free']+=1
    ts=[t for t in triangles if G&t==t]
    k=max(len(p) for p,b in allpack(ts))
    for p,b in allpack(ts):
        if len(p)==k: analyse(ts,p,b,edges)
def main(file):
    with open(file,'rb') as f:
        n=f.read(1)[0]-63
        f.seek(0)
        edges={1<<i:{x,y} for i,(x,y) in enumerate((x,y) for y in range(n) for x in range(y))}
        def subgraphs(r):
            return [sum(i for i,e in edges.items() if e<=set(S)) for S in combinations(range(n),r)]
        ts,ks=subgraphs(3),subgraphs(4)
        for row in f:
            assert row[0]==63+n
            G=int(''.join(format(b-63,'06b') for b in row.strip()[1:])[::-1],2)
            run(n,G,edges,ts,ks)
    print(file,counts,flush=True)
if __name__=='__main__':
    for f in sys.argv[1:]:
        counts.clear()
        main(f)
