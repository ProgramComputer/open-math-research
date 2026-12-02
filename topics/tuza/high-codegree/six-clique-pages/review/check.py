#!/usr/bin/env python3
"""Exact direct check of a separated-page benchmark obstruction and repair."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

CENTERS=range(6)
PAIRS=list(combinations(CENTERS,2))
PAGE={e:6+i for i,e in enumerate(PAIRS)}
PARTNER={0:1,1:0,2:3,3:2,4:5,5:4}
COLOR={i:int(i>=3) for i in CENTERS}

def edge(a,b):return tuple(sorted((a,b)))
def page(a,b):return PAGE[edge(a,b)]
def private(i):return 21+i

def graph():
    es=set(PAIRS)
    for (i,j),p in PAGE.items():es|={edge(i,p),edge(j,p)}
    for i in CENTERS:
        ordinary=[page(i,j) for j in CENTERS if j not in (i,PARTNER[i])]
        es|={edge(i,private(i))}
        es|={edge(private(i),page(i,j)) for j in CENTERS if j!=i}
        es|=set(combinations(sorted(ordinary),2))
    return es

def triangles(es):
    vv={v for e in es for v in e}
    return [t for t in combinations(sorted(vv),3) if set(combinations(t,2))<=es]

def verify(es,packing,selected):
    marked={e for e in es if e[0]<6}
    used=set()
    for t in packing:
        te=set(combinations(sorted(t),2))
        assert len(te)==3 and te<=es and not used&te
        used|=te
    assert selected<=es and used-marked<=selected
    target=[t for t in triangles(es) if min(t)<6]
    assert all(set(combinations(t,2))&selected for t in target)
    return {'packing':len(packing),'selected':len(selected),'marked_triangles':len(target),
            'defect':len(selected)-2*len(packing)}

def generalized_model(missing,low,core_packing):
    missing=set(map(tuple,missing));low=set(low)
    present={p:v for p,v in PAGE.items() if p not in missing}
    es=set(PAIRS);packing=[];exterior={i:set() for i in CENTERS};next_vertex=21
    for (i,j),v in present.items():
        es|={edge(i,v),edge(j,v)};exterior[i].add(v);exterior[j].add(v)
        packing.append((i,j,v))
    for i in CENTERS:
        target=5 if i in low else 6
        while len(exterior[i])<target:
            v=next_vertex;next_vertex+=1;exterior[i].add(v);es.add(edge(i,v))
    selected={e for e in PAIRS if COLOR[e[0]]==COLOR[e[1]]}
    forced={i:set() for i in CENTERS}
    for (i,j),v in present.items():
        if COLOR[i]!=COLOR[j]:
            assigned=i if j-i==3 else j
            forced[assigned].add(v)
    extra=0
    for i in CENTERS:
        assert len(forced[i])<=2
        choose=set(forced[i]);target=max(len(choose),len(exterior[i])-3)
        for v in sorted(exterior[i]):
            if len(choose)==target:break
            choose.add(v)
        remain=sorted(exterior[i]-choose);assert len(remain)<=3
        selected|={edge(i,v) for v in choose}
        rim=set(combinations(remain,2));es|=rim
        if len(remain)==3:
            packing.append(tuple(remain));selected|=rim;extra+=1
        elif len(remain)==2:selected.add(edge(i,remain[0]))
    for t in core_packing:
        assert set(combinations(t,2))<=missing
    packing+=list(core_packing)
    outcome=verify(es,packing,selected)
    tri=triangles(es);degrees=Counter(v for e in es for v in e)
    books=Counter(e for t in tri for e in combinations(t,2))
    assert max(degrees.values())<=11 and max(books.values())<=5
    assert sum(degrees[i]<=10 for i in CENTERS)==len(low)
    assert 2*(len(missing)-len(core_packing))<=len(low) and outcome['defect']<=0
    return {'missing':len(missing),'low_centers':len(low),'missing_core_triangles':len(core_packing),
            'exterior_triangles':extra,**outcome}

def local_rule_checks():
    checked=0
    for n in range(7):
        for forced in range(min(2,n)+1):
            q=max(forced,n-3);r=n-q
            for mask in range(1<<(r*(r-1)//2)):
                pairs=list(combinations(range(r),2));rim={e for j,e in enumerate(pairs) if mask>>j&1}
                if r==3 and len(rim)==3:
                    chosen=set();selected_rim=rim;packed=1
                elif r==3:
                    a,b=next(e for e in pairs if e not in rim)
                    chosen=set(range(r))-{a,b};selected_rim=set();packed=0
                elif r==2:chosen={0};selected_rim=set();packed=0
                else:chosen=set();selected_rim=set();packed=0
                assert all(set(e)&chosen or e in selected_rim for e in rim)
                cost=q+len(chosen)+len(selected_rim)-2*packed
                assert cost<=4 and (n>5 or cost<=3)
                checked+=1
    cross=[(i,j) for i in range(3) for j in range(3,6)]
    for mask in range(1<<9):
        counts=Counter(i if j-i==3 else j for k,(i,j) in enumerate(cross) if mask>>k&1)
        assert not counts or max(counts.values())<=2
    return {'residual_local_cases':checked,'crossing_presence_patterns':512}

def main():
    es=graph();tri=triangles(es);degree=Counter(v for e in es for v in e)
    books=Counter(e for t in tri for e in combinations(t,2))
    assert max(degree.values())==11 and max(books.values())==5
    assert all(books[e]==5 for e in PAIRS)
    packing=[(i,j,p) for (i,j),p in PAGE.items()]
    core={e for e in PAIRS if COLOR[e[0]]==COLOR[e[1]]}
    chosen={}
    for i in CENTERS:
        omit=next(j for j in CENTERS if j not in (i,PARTNER[i]) and COLOR[j]==COLOR[i])
        chosen[i]={edge(i,private(i))}|{edge(i,page(i,j)) for j in CENTERS if j not in (i,PARTNER[i],omit)}
        assert len(chosen[i])==4
    fixed_cover=core|{edge(2,3)}|set().union(*chosen.values())
    fixed=verify(es,packing,fixed_cover);assert fixed['selected']==31
    # One residual exterior triangle repairs the fixed page packing.
    t=(page(2,0),page(2,1),private(2))
    repair=core|set().union(*(chosen[i] for i in CENTERS if i!=2))
    repair|={edge(2,page(2,j)) for j in CENTERS if COLOR[j]!=COLOR[2]}
    repair|=set(combinations(sorted(t),2))
    repaired=verify(es,packing+[t],repair);assert repaired['defect']==0 and repaired['packing']==16
    # The parent's uniform construction uses both residual triangles here.
    uniform_packing=list(packing);uniform_cover=set(core);extra=0
    for i in CENTERS:
        uniform_cover|={edge(i,page(i,j)) for j in CENTERS if COLOR[j]!=COLOR[i]}
        residual=[page(i,j) for j in CENTERS if j!=i and COLOR[j]==COLOR[i]]+[private(i)]
        rim=set(combinations(sorted(residual),2))
        if rim<=es:
            uniform_packing.append(tuple(residual));uniform_cover|=rim;extra+=1
        else:
            a,b=next(e for e in combinations(residual,2) if edge(*e) not in es)
            c=next(v for v in residual if v not in (a,b));uniform_cover.add(edge(i,c))
    uniform=verify(es,uniform_packing,uniform_cover)
    assert extra==2 and uniform['defect']==0
    # Every minimum (six-edge) clique cover is two disjoint triples. A perfect
    # matching cannot be contained inside two odd-order triples.
    cuts=[set((0,*c)) for c in combinations(range(1,6),2)]
    assert len(cuts)==10 and all(any((i in c)!=(PARTNER[i] in c) for i in CENTERS) for c in cuts)
    core_tri=list(combinations(CENTERS,3))
    six_covers=[]
    for k in range(7):
        covers=[set(c) for c in combinations(PAIRS,k) if all(set(combinations(t,2))&set(c) for t in core_tri)]
        if covers:
            assert k==6;six_covers=covers;break
    assert {frozenset(e for e in PAIRS if (e[0] in c)==(e[1] in c)) for c in cuts}==set(map(frozenset,six_covers))
    general=[generalized_model([(0,1)],[0,1],[]),
             generalized_model([(0,1),(2,3)],[0,1,2,3],[]),
             generalized_model([(0,1),(0,2),(1,2)],[0,1,2,3],[(0,1,2)]),
             generalized_model([(0,1),(0,2),(1,2),(3,4)],list(CENTERS),[(0,1,2)])]
    result={'status':'Direct separated-page examples, local rules and repaired witnesses passed','order':len(degree),
            'maximum_degree':max(degree.values()),'maximum_triangle_codegree':max(books.values()),
            'fixed_page_packing':fixed,
            'fixed_page_packing_minimum_selected_edges':31,
            'minimum_lower_bound_scope':'Paper argument in README, not an independent optimization program',
            'one_triangle_repair':repaired,'uniform_construction':uniform,
            'local_uniform_rule':local_rule_checks(),'missing_page_examples':general,
            'scope':'Fixed-packing obstruction and positive separated-page reductions; not a Tuza counterexample or a general book-five theorem',
            'formal_verification':'None'}
    if result != json.loads((Path(__file__).parent/'results.json').read_text()):
        raise ValueError('stored counts disagree with the independent replay')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
