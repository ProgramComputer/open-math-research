"""Standalone read-only C4-missing domain and31599 singleton witness replay.

Python3 only by default. --rediscover-singletons additionally requires C++17.
Only explicit output/export flags request persistent writes.
"""
from itertools import combinations,permutations
from functools import lru_cache

SHAPES={'cycle4':((0,1),(0,3),(1,2),(2,3))}
PAIRS=tuple(combinations(range(5),2))
OUTSIDE_PERMS=tuple(permutations(range(5)))
EDGE_IMAGES=tuple(tuple(PAIRS.index(tuple(sorted((p[a],p[b])))) for a,b in PAIRS)
                  for p in OUTSIDE_PERMS)
MASK_IMAGES=tuple(tuple(sum(1<<p[v] for v in range(5) if mask>>v&1) for mask in range(32))
                  for p in OUTSIDE_PERMS)
GRAPH_IMAGES=tuple(tuple(sum(1<<image[j] for j in range(10) if graph>>j&1)
                        for graph in range(1024)) for image in EDGE_IMAGES)
MIN_GRAPH=tuple(min(images[g] for images in GRAPH_IMAGES) for g in range(1024))
TO_MIN=tuple(tuple(i for i,images in enumerate(GRAPH_IMAGES) if images[g]==MIN_GRAPH[g])
             for g in range(1024))


def require(condition,message):
    if not condition:
        raise RuntimeError(message)


@lru_cache(None)
def shape_data(name):
    missing=SHAPES[name]
    tips=1+max(v for e in missing for v in e)
    centers=7-tips
    capacity=tuple(sum(v in e for e in missing) for v in range(tips))
    aut=tuple(p for p in permutations(range(tips))
              if {tuple(sorted((p[a],p[b]))) for a,b in missing}==set(missing))
    tip_images=tuple(tuple(sum(1<<p[v] for v in range(tips) if mask>>v&1)
                           for mask in range(1<<tips)) for p in aut)
    return missing,tips,centers,capacity,aut,tip_images


def validate_site(name,graph,parents):
    missing,n,s,capacity,aut,tip_images=shape_data(name)
    require(0<=graph<1024 and len(parents)==n,"site size")
    require(all(0<=p<32 and p.bit_count()<=bound for p,bound in zip(parents,capacity)),
            "tip contact capacity")
    degree=[sum(bool(graph>>j&1) and v in e for j,e in enumerate(PAIRS)) for v in range(5)]
    total=[degree[v]+sum(bool(p>>v&1) for p in parents) for v in range(5)]
    require(all(d==0 or 2<=d<=5 for d in total),"exterior spoke codegree")
    return total


def encode(n,edges):
    bits=[int((a,b) in edges) for b in range(1,n) for a in range(b)]
    bits += [0]*(-len(bits)%6)
    return chr(63+n)+"".join(chr(63+sum(bits[k+j]<<(5-j) for j in range(6)))
                             for k in range(0,len(bits),6))


def full_link(name,graph,parents):
    total=validate_site(name,graph,parents)
    missing,n,s,capacity,aut,tip_images=shape_data(name)
    live=[v for v in range(5) if total[v]]
    pos={v:6+i for i,v in enumerate(live)}
    absent={tuple(sorted((s-1+a,s-1+b))) for a,b in missing}
    edges=set(combinations(range(6),2))-absent
    for tip,p in enumerate(parents):
        for v in range(5):
            if p>>v&1:
                edges.add((s-1+tip,pos[v]))
    edges|={tuple(sorted((pos[a],pos[b]))) for j,(a,b) in enumerate(PAIRS) if graph>>j&1}
    order=6+len(live)
    require(order<=11 and all(2<=sum(v in e for e in edges)<=5 for v in range(order)),
            "full link degree")
    ordered=[(a,b) for b in range(1,order) for a in range(b) if (a,b) in edges]
    return order,edges,ordered,encode(order,edges)


def canonical_graph_first(name,graph,columns):
    missing,n,s,capacity,aut,tip_images=shape_data(name)
    parents=tuple(sum(1<<v for v,b in enumerate(columns) if b>>i&1) for i in range(n))
    best=None
    for pi in TO_MIN[graph]:
        mapping=MASK_IMAGES[pi]
        for h in aut:
            candidate=tuple(mapping[parents[h[i]]] for i in range(n))
            if best is None or candidate<best:
                best=candidate
    return (MIN_GRAPH[graph],*best)


def column_domain(name):
    missing,n,s,capacity,aut,tip_images=shape_data(name)
    contacts=[]
    def extend(start,remaining,columns):
        if len(columns)==5:
            contacts.append(tuple(columns));return
        for b in range(start,1<<n):
            if all(not (b>>i&1) or remaining[i] for i in range(n)):
                extend(b,tuple(remaining[i]-int(bool(b>>i&1)) for i in range(n)),columns+[b])
    extend(0,capacity,[])
    seen_contacts=set();domain=set();labelled=0;contact_orbits=0
    for columns in contacts:
        if columns in seen_contacts:
            continue
        orbit={tuple(sorted(mapping[b] for b in columns)) for mapping in tip_images}
        seen_contacts|=orbit
        require(columns==min(orbit),"contact-first canonical representative")
        contact_orbits+=1
        # The stabilizer of this contact multiset may move equal-weight
        # columns even when their actual tip masks differ. Count every tip
        # automorphism realizing each exterior permutation.
        stabilizer={}
        for pi,p in enumerate(OUTSIDE_PERMS):
            multiplicity=sum(all(columns[p[v]]==mapping[columns[v]] for v in range(5))
                             for mapping in tip_images)
            if multiplicity:
                stabilizer[pi]=multiplicity
        seen_graphs=set()
        weights=tuple(b.bit_count() for b in columns)
        for graph in range(1024):
            if graph in seen_graphs:
                continue
            images={GRAPH_IMAGES[pi][graph] for pi in stabilizer}
            seen_graphs|=images
            require(graph==min(images),"graph representative in contact stabilizer")
            degree=[sum(bool(graph>>j&1) and v in e for j,e in enumerate(PAIRS)) for v in range(5)]
            if any(d+w==1 or d+w>5 for d,w in zip(degree,weights)):
                continue
            key=canonical_graph_first(name,graph,columns)
            require(key not in domain,"duplicate contact-first full orbit")
            domain.add(key)
            size_stabilizer=sum(mult for pi,mult in stabilizer.items() if GRAPH_IMAGES[pi][graph]==graph)
            require((120*len(aut))%size_stabilizer==0,"orbit-stabilizer arithmetic")
            labelled+=120*len(aut)//size_stabilizer
    require(len(seen_contacts)==len(contacts),"contact orbit coverage")
    return sorted(domain),dict(contact_multisets=len(contacts),contact_orbits=contact_orbits,
                               site_types=len(domain),labelled_admissible_sites=labelled,
                               tip_automorphisms=len(aut))

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
import time

HERE=Path(__file__).resolve().parent

@lru_cache(None)
def decompose(edges):
    if not edges:
        return ()
    a,b=min(edges)
    for c in sorted({v for e in edges for v in e}):
        triangle=tuple(sorted((a,b,c)))
        if len(set(triangle))==3:
            boundary=set(combinations(triangle,2))
            if boundary<=edges:
                rest=decompose(frozenset(edges-boundary))
                if rest is not None:
                    return (triangle,)+rest
    return None


def check_certificate(site,parents,r,m,q):
    n,link,ordered,code=full_link("cycle4",site,parents)
    require(0<=r<1<<len(ordered) and 0<=m<1<<len(ordered) and 0<=q<1<<n,"singleton mask")
    redges={e for j,e in enumerate(ordered) if r>>j&1}
    medges={e for j,e in enumerate(ordered) if m>>j&1}
    triangles=decompose(frozenset(redges))
    require(triangles is not None and not redges&medges,"singleton triangle packing")
    ends=[v for e in medges for v in e]
    require(len(ends)==len(set(ends)),"singleton matching")
    packing=list(triangles)+[(a,b,n) for a,b in medges]
    selected=redges|medges|{(v,n) for v in range(n) if q>>v&1}
    graph=link|{(v,n) for v in range(n)}
    used=set()
    for triangle in packing:
        boundary=set(combinations(triangle,2))
        require(boundary<=graph and not boundary&used,"ambient packing collision")
        used|=boundary
    require(selected<=graph and {e for e in used if max(e)<n}<=selected,"outside packed edge")
    require(all({(a,b),(a,n),(b,n)}&selected for a,b in link),"uncovered triangle at center")
    require(packing and len(selected)<=2*len(packing),"singleton budget")
    return dict(site=site,parents=parents,graph6=code,order=n,
                triangles=[list(t) for t in triangles],matching=[list(e) for e in sorted(medges)],
                cover=[v for v in range(n) if q>>v&1],credit_slack=2*len(packing)-len(selected))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rediscover-singletons",action="store_true")
    parser.add_argument("--compare-scratch",type=Path)
    parser.add_argument("--output",type=Path)
    parser.add_argument("--export-certificates",type=Path)
    args=parser.parse_args()
    started=time.monotonic()
    domain,stats=column_domain("cycle4")
    require(len(domain)==42684,"independent domain count")
    domain_text="".join(" ".join(map(str,row))+"\n" for row in domain)
    domain_hash=sha256(domain_text.encode()).hexdigest()
    hints=json.loads((HERE/"positive-hints.json").read_text())
    require(hints["version"]==1 and hints["domain_sha256"]==domain_hash,"hint/domain join differs")
    missing,n,s,capacity,aut,tip_images=shape_data("cycle4")
    expected_maps=[[mapping[f]*16+mapping[q] for f in range(16) for q in range(16)] for mapping in tip_images]
    frozen_maps=json.loads((HERE/"boundary-maps.json").read_text())
    require(len(aut)==8 and expected_maps==frozen_maps,"boundary label maps differ")
    by_id={};modes=Counter();slacks=Counter();jobs=[]
    literal=[] if args.export_certificates else None
    for record in hints["hints"]:
        require(len(record)==4,"hint format")
        ident,r,m,q=record
        require(type(ident) is int and 0<=ident<len(domain) and ident not in by_id,"hint type ID")
        site,*parents=domain[ident]
        cert=check_certificate(site,parents,r,m,q)
        cert["id"]=ident
        by_id[ident]=record
        modes["ordinary" if not r else "augmented"]+=1;slacks[cert["credit_slack"]]+=1
        if literal is not None:
            literal.append(cert)
        if args.rediscover_singletons:
            jobs.append((ident,site,parents,cert["graph6"]))
    require(list(by_id)==sorted(by_id) and len(by_id)==31599,"positive hint count/order")
    retained=[]
    for ident,row in enumerate(domain):
        if ident not in by_id:
            site,*parents=row
            full_link("cycle4",site,parents) # All retained full links/active labels checked.
            retained.append([ident,*row])
    require(len(retained)==11085,"retained count")
    require(retained==json.loads((HERE/"retained-sites.json").read_text()),"retained-domain join differs")
    result=dict(verdict="pass",domain=stats,total_site_types=42684,
                positive_singleton_removals=len(by_id),positive_modes=dict(modes),
                credit_slack_histogram=dict(sorted(slacks.items())),retained_sites=len(retained),
                boundary_permutations_checked=len(expected_maps),domain_order_sha256=domain_hash,
                read_only_default=True,
                scope="complete geometry/labels and31599 positive witnesses; no price or adaptive coverage claim",
                formal_verification="none; no Lean/Rocq proof")
    if args.rediscover_singletons:
        with tempfile.TemporaryDirectory(prefix="adaptive-c4-singletons-") as directory:
            executable=Path(directory)/"singletons"
            subprocess.run(["c++","-std=c++17","-O3",str(HERE/"singletons.cpp"),"-o",str(executable)],check=True)
            output=subprocess.check_output([str(executable)],input="\n".join(row[3] for row in jobs)+"\n",text=True)
        lines=output.splitlines();require(len(lines)==31599,"fresh constructor length")
        for (ident,site,parents,code),line in zip(jobs,lines):
            actual,mode,*words=line.split()
            require(actual==code and mode=="S" and len(words)==3,"fresh positive constructor failure")
            check_certificate(site,parents,*map(int,words))
        result["fresh_singleton_reconstructions"]=31599
    if args.compare_scratch:
        scratch=args.compare_scratch
        require((scratch/"cycle4-domain").read_text()==domain_text,"scratch canonical domain differs")
        prices=(scratch/"cycle4-full-prices").read_text().splitlines()
        require(len(prices)==len(domain),"scratch price-row count")
        for ident,(row,line) in enumerate(zip(domain,prices)):
            words=line.split();head=list(map(int,words[:6]))
            require(head[:5]==list(row) and head[5] in (0,1),"scratch type/label join")
            require(bool(head[5])==(ident in by_id),"scratch singleton classification differs")
            require(len(words)==6+(0 if head[5] else 256),"scratch row length")
        maps=[list(map(int,line.split())) for line in (scratch/"cycle4-perm").read_text().splitlines()]
        require(maps==expected_maps,"scratch boundary maps differ")
        result["scratch_domain_classification_and_boundary_maps_match"]=True
    result["file_sha256"]={name:sha256((HERE/name).read_bytes()).hexdigest() for name in
                           ("check.py","singletons.cpp","positive-hints.json",
                            "retained-sites.json","boundary-maps.json")}
    result["elapsed_seconds"]=round(time.monotonic()-started,3)
    if args.export_certificates:
        args.export_certificates.write_text("".join(json.dumps(cert,separators=(",",":"))+"\n" for cert in literal))
    text=json.dumps(result,indent=2)+"\n"
    if args.output:
        args.output.write_text(text)
    print(text,end="")


if __name__=="__main__":
    main()
