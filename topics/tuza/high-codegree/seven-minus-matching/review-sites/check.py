"""Standalone read-only unpruned site census and three-coordinate inequality.

Python3 standard library only. Scratch comparisons and persistent exports are
optional; no external data or compiler is required by the default replay.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations,product
import json
from pathlib import Path
import time

HERE=Path(__file__).resolve().parent
PAIRS=tuple(combinations(range(5),2))
ENDS=tuple((1<<a)|(1<<b) for a,b in PAIRS)
TOUCH=tuple(sum(1<<j for j,end in enumerate(ENDS) if end&q) for q in range(32))
ATTACHMENTS=tuple(product(range(6),repeat=4))
ATTACH_INDEX={a:i for i,a in enumerate(ATTACHMENTS)}
COORDINATES=((0,0),(0,15),(15,15))
EXCEPTIONS={(0,0,0,1,1),(0,0,1,0,1),(19,3,3,4,4),(19,3,4,3,4)}


def require(test,message):
    if not test:
        raise RuntimeError(message)


def census():
    counts=[tuple(a.count(v) for v in range(5)) for a in ATTACHMENTS]
    valid=set()
    for mask in range(1024):
        degree=[sum(bool(mask>>j&1) and bool(end>>v&1) for j,end in enumerate(ENDS))
                for v in range(5)]
        for ai,num in enumerate(counts):
            if all(d+n!=1 and d+n<=5 for d,n in zip(degree,num)):
                valid.add(mask*1296+ai)
    mask_maps=[];attach_maps=[]
    for i in range(4):
        p=list(range(6));p[i],p[i+1]=p[i+1],p[i]
        emap=[PAIRS.index(tuple(sorted((p[a],p[b])))) for a,b in PAIRS]
        mask_maps.append([sum(1<<emap[j] for j in range(10) if mask>>j&1)
                          for mask in range(1024)])
        attach_maps.append([ATTACH_INDEX[tuple(p[v] for v in a)] for a in ATTACHMENTS])
    rim_maps=[]
    for p in ((1,0,2,3),(0,1,3,2),(2,3,0,1)):
        rim_maps.append([ATTACH_INDEX[tuple(a[p[i]] for i in range(4))] for a in ATTACHMENTS])
    # One-stage quotient of (graph,contacts), independently of the producer's
    # graph-first quotient followed by Aut(graph) x D8 on the contacts.
    visited=set();types=[];sizes=[]
    for seed in sorted(valid):
        if seed in visited:
            continue
        orbit,queue={seed},[seed]
        for value in queue:
            mask,ai=divmod(value,1296)
            images=[mask_maps[g][mask]*1296+attach_maps[g][ai] for g in range(4)]
            images += [mask*1296+mapping[ai] for mapping in rim_maps]
            for image in images:
                require(image in valid,"symmetry leaves admissible domain")
                if image not in orbit:
                    orbit.add(image);queue.append(image)
        require(not visited&orbit and seed==min(orbit),"orbit overlap or representative")
        visited|=orbit
        mask,ai=divmod(seed,1296)
        types.append((mask,*ATTACHMENTS[ai]));sizes.append(len(orbit))
    require(visited==valid and len(types)==1295,"site census")
    return types,len(valid),dict(sorted(Counter(sizes).items()))


def matching_universe():
    matching={}
    for m in range(1024):
        vertices=0
        for j,end in enumerate(ENDS):
            if m>>j&1:
                if vertices&end:
                    break
                vertices|=end
        else:
            matching[m]=vertices
    require(len(matching)==26,"matching universe")
    return matching


MATCHINGS=matching_universe()
TRI_PACKINGS={0:()}
for t in combinations(range(5),3):
    triangle=sum(1<<PAIRS.index(e) for e in combinations(t,2))
    TRI_PACKINGS.update({m|triangle:packing+(t,) for m,packing in list(TRI_PACKINGS.items())
                         if not m&triangle})
require(len(TRI_PACKINGS)==26,"triangle-packing universe")


@lru_cache(None)
def best_matching(graph,available):
    return min((m for m,v in MATCHINGS.items() if not m&~graph and not v&~available),
               key=lambda m:(-m.bit_count(),m))


@lru_cache(None)
def full_price(graph,available,required):
    # Cover-first exact reconstruction: uncovered residual edges are forced
    # into a matching, which is then maximally extended on unused free vertices.
    best=None
    for r in TRI_PACKINGS:
        if r&~graph:
            continue
        remaining=graph^r
        for q in range(32):
            if q&required!=required:
                continue
            forced=remaining&~TOUCH[q]
            if forced not in MATCHINGS or MATCHINGS[forced]&~available:
                continue
            extra=best_matching(remaining,available&~MATCHINGS[forced])
            m=forced|extra
            cost=r.bit_count()//3+q.bit_count()-m.bit_count()
            row=(cost,r,m,q)
            if best is None or row<best:
                best=row
    require(best is not None,"no full-star price witness")
    return best


def local_price(site,attachments,free,required):
    best=None
    for t in range(16):
        if t&~free:
            continue
        used=0
        for a in range(4):
            if t>>a&1:
                p=attachments[a]
                if p==5 or used>>p&1:
                    break
                used|=1<<p
        else:
            q=0
            for a,p in enumerate(attachments):
                if (required&~t)>>a&1 and p!=5:
                    q|=1<<p
            old,r,m,selected=full_price(site,31^used,q)
            new_matching=best_matching(site,q&~used)
            alternative=(used|q).bit_count()-new_matching.bit_count()
            if alternative<old:
                row=(-t.bit_count()+alternative,t,1,0,new_matching,used|q)
            else:
                row=(-t.bit_count()+old,t,0,r,m,selected)
            if best is None or row<best:
                best=row
    require(best is not None,"no local price")
    return best


def geometry(site,attachments):
    core={e for e in combinations(range(7),2) if e not in {(3,4),(5,6)}}
    active=0
    for j,end in enumerate(ENDS):
        if site>>j&1:
            active|=end
    for p in attachments:
        if p!=5:
            active|=1<<p
    graph=core|{(0,7+p) for p in range(5) if active>>p&1}
    graph|={(7+a,7+b) for j,(a,b) in enumerate(PAIRS) if site>>j&1}
    graph|={(3+a,7+p) for a,p in enumerate(attachments) if p!=5}
    return core,graph,active


def check_local(site,attachments,free,required,witness):
    cost,t,partial,r,m,q=witness
    core,graph,active=geometry(site,attachments)
    require(not t&~free and not q&~active,"unavailable local vertex or spoke")
    used=0;packing=[];selected=set()
    for a in range(4):
        if t>>a&1:
            p=attachments[a]
            require(p!=5 and not used>>p&1,"invalid contact matching")
            used|=1<<p;packing.append((0,3+a,7+p));selected.add((3+a,7+p))
    require(r in TRI_PACKINGS and not (r|m)&~site and not r&m,"bad exterior packing")
    require(m in MATCHINGS and not MATCHINGS[m]&used,"exterior matching hits spent spoke")
    packing += [tuple(7+v for v in triangle) for triangle in TRI_PACKINGS[r]]
    packing += [(0,7+a,7+b) for j,(a,b) in enumerate(PAIRS) if m>>j&1]
    selected|={(7+a,7+b) for j,(a,b) in enumerate(PAIRS) if (r|m)>>j&1}
    selected|={(0,7+p) for p in range(5) if q>>p&1}
    required_pages=0
    for a,p in enumerate(attachments):
        if (required&~t)>>a&1 and p!=5:
            required_pages|=1<<p
    if partial:
        require(partial==1 and r==0 and q==used|required_pages,"partial spoke selection")
        require(not MATCHINGS[m]&~(required_pages&~used),"partial matching outside required spokes")
    else:
        require(q&required_pages==required_pages,"omitted required exterior spoke")
        require(not (site&~(r|m))&~TOUCH[q],"uncovered exterior edge")
    # A deliberately generous actual core cover realizes this abstract boundary:
    # all internal edges except the required center-rim edges are selected.
    core_cover=core-{(0,3+a) for a in range(4) if required>>a&1}
    marked={e for e in core if 0 in e}
    if not partial:
        marked|={(0,7+p) for p in range(5) if active>>p&1}
    require(selected<=graph,"local selected nonedge")
    spent=set()
    for triangle in packing:
        boundary=set(combinations(triangle,2))
        require(boundary<=graph and not boundary&spent,"local packing collision")
        spent|=boundary
    require(spent-marked<=selected,"packed edge outside marked set not selected")
    require(cost==len(selected)-2*len(packing),"wrong actual local deficit")
    for edge in marked:
        for v in range(12):
            if v in edge:
                continue
            boundary={tuple(sorted(e)) for e in (edge,(edge[0],v),(edge[1],v))}
            if boundary<=graph:
                require(bool(boundary&(selected|core_cover)),"uncovered local marked triangle")


def exception_certificate(key):
    site,*attachments=key
    core,graph,active=geometry(site,attachments)
    p,q=(0,1) if site==0 else (3,4)
    crossed=attachments[0]!=attachments[1]
    matching=[(1,2),(3,7+p)]
    matching += [(6,7+q),(4,5)] if crossed else [(5,7+q),(4,6)]
    cover=[3,4,5,6]
    if site==19:
        matching.append((7,8));cover.append(9)
    matching=[tuple(sorted(e)) for e in matching]
    ends=[v for e in matching for v in e]
    require(len(ends)==len(set(ends)) and set(matching)<=graph,"exception nonmatching")
    packing=[tuple(sorted((0,*e))) for e in matching]
    selected=set(matching)|{(0,v) for v in cover}
    used=set()
    for t in packing:
        boundary=set(combinations(t,2))
        require(boundary<=graph and not boundary&used,"exception packing")
        used|=boundary
    neighbors={v for a,v in graph if a==0}
    for a,b in combinations(sorted(neighbors),2):
        if (a,b) in graph:
            require(bool({(0,a),(0,b),(a,b)}&selected),"exception uncovered center triangle")
    require({e for e in used if min(e)>0}<=selected,"exception outside edge")
    require(len(selected)==2*len(packing),"exception budget")
    return dict(site=site,attachments=attachments,matching=[list(e) for e in matching],
                cover=cover,packing=[list(t) for t in packing],selected=[list(e) for e in sorted(selected)])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-scratch",type=Path)
    parser.add_argument("--output",type=Path)
    parser.add_argument("--export-prices",type=Path)
    args=parser.parse_args()
    started=time.monotonic()
    types,labelled,orbits=census()
    table=[];bad=set();sum_hist=Counter();modes=Counter()
    for key in types:
        site,*attachments=key
        witnesses=[]
        for free,required in COORDINATES:
            w=local_price(site,attachments,free,required)
            check_local(site,attachments,free,required,w)
            witnesses.append(w);modes[w[2]]+=1
        values=[w[0] for w in witnesses]
        total=sum(values);sum_hist[total]+=1
        if total>1:
            bad.add(key)
        table.append(dict(site=site,attachments=attachments,cost=values))
    require(bad==EXCEPTIONS,"unexpected failure of three-coordinate inequality")
    require(all(row["cost"]==[0,2,0] for row in table
                if (row["site"],*row["attachments"]) in bad),"exception values")
    certificates=[exception_certificate(key) for key in sorted(EXCEPTIONS)]
    literal=json.loads((HERE/"exception-certificates.json").read_text())
    require(certificates==literal,"literal singleton certificates differ")
    result=dict(verdict="pass",unpruned_site_types=len(types),labelled_admissible_patterns=labelled,
                orbit_size_histogram=orbits,checked_local_coordinates=len(types)*3,
                sum_histogram=dict(sorted(sum_hist.items())),exception_types=len(bad),
                direct_singleton_certificates=len(certificates),exception_costs=[0,2,0],
                selected_witness_modes=dict(modes),read_only_default=True,
                caps_used="degree<=11 at the three singleton centers and codegree<=5 only on their incident edges",
                full_singleton_pruning_or_pareto_audited=False,
                formal_verification="none; no Lean/Rocq proof")
    if args.compare_scratch:
        scratch=args.compare_scratch
        source=[tuple(map(int,line.split())) for line in (scratch/"site-input").read_text().splitlines()]
        require(source==types,"producer site domain differs")
        observed={(row["site"],*row["attachments"]):row["cost"] for row in table}
        count=0
        for line in (scratch/"prices").read_text().splitlines():
            m,*rest=map(int,line.split());attachments=rest[:4];prices=rest[4:]
            require(len(prices)==256,"producer price row length")
            values=[prices[f*16+q] for f,q in COORDINATES]
            require(values==observed[(m,*attachments)],"producer three-coordinate prices differ")
            count+=1
        require(count==843,"producer surviving row count")
        result["scratch_comparison_rows"]=count
    result["file_sha256"]={name:sha256((HERE/name).read_bytes()).hexdigest()
                           for name in ("check.py","exception-certificates.json")}
    result["elapsed_seconds"]=round(time.monotonic()-started,3)
    if args.export_prices:
        args.export_prices.write_text(json.dumps(table,indent=2)+"\n")
    text=json.dumps(result,indent=2)+"\n"
    if args.output:
        args.output.write_text(text)
    print(text,end="")


if __name__=="__main__":
    main()
