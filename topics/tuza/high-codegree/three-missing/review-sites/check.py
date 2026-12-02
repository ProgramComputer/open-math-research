"""Standalone read-only contact-first domains and54 singleton certificates.

Default: Python3 standard library only. Fresh reconstruction additionally uses
C++17. Only explicit export/output options request persistent writes.
"""
from itertools import combinations,permutations
from functools import lru_cache

SHAPES={"triangle":((0,1),(0,2),(1,2)),
        "path4":((0,1),(1,2),(2,3)),
        "path3edge":((0,1),(1,2),(3,4))}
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
EXPECTED={"triangle":4353,"path4":22472,"path3edge":32175}
REQUIRED={"triangle":19,"path4":11,"path3edge":24}

@lru_cache(None)
def decompose(edges):
    if not edges:
        return ()
    a,b=min(edges)
    for c in sorted({v for e in edges for v in e}):
        t=tuple(sorted((a,b,c)))
        if len(set(t))==3:
            boundary=set(combinations(t,2))
            if boundary<=edges:
                remainder=decompose(frozenset(edges-boundary))
                if remainder is not None:
                    return (t,)+remainder
    return None


def verify_singleton(shape,site,parents,r,m,q):
    n,link,ordered,code=full_link(shape,site,parents)
    require(0<=r<1<<len(ordered) and 0<=m<1<<len(ordered) and 0<=q<1<<n,"mask range")
    redges={e for j,e in enumerate(ordered) if r>>j&1}
    medges={e for j,e in enumerate(ordered) if m>>j&1}
    triangles=decompose(frozenset(redges))
    require(triangles is not None and not redges&medges,"invalid link triangle packing")
    ends=[v for e in medges for v in e]
    require(len(ends)==len(set(ends)),"not a matching")
    selected=redges|medges|{(v,n) for v in range(n) if q>>v&1}
    packing=list(triangles)+[(a,b,n) for a,b in medges]
    graph=link|{(v,n) for v in range(n)}
    used=set()
    for t in packing:
        boundary=set(combinations(t,2))
        require(boundary<=graph and not boundary&used,"ambient packing collision")
        used|=boundary
    require(selected<=graph and {e for e in used if max(e)<n}<=selected,"unselected packed exterior edge")
    require(all({(a,b),(a,n),(b,n)}&selected for a,b in link),"uncovered center triangle")
    require(packing and len(selected)<=2*len(packing),"singleton budget")
    return dict(shape=shape,site=site,parents=parents,graph6=code,order=n,
                triangles=[list(t) for t in triangles],matching=[list(e) for e in sorted(medges)],
                cover=[v for v in range(n) if q>>v&1],
                credit_slack=2*len(packing)-len(selected))


def stored_singleton(cert):
    shape,site,parents=cert["shape"],cert["site"],tuple(cert["parents"])
    n,link,ordered,code=full_link(shape,site,parents)
    require(cert["order"]==n and cert["graph6"]==code,"stored singleton identity")
    triangles=[tuple(t) for t in cert["triangles"]]
    matching=[tuple(e) for e in cert["matching"]]
    q=cert["cover"]
    require(len(q)==len(set(q)) and all(type(v) is int and 0<=v<n for v in q),"stored cover")
    ends=[v for e in matching for v in e]
    require(len(ends)==len(set(ends)) and all(len(e)==2 and e[0]<e[1] and e in link for e in matching),
            "stored matching")
    selected=set(matching)|{(v,n) for v in q}
    for triangle in triangles:
        require(len(triangle)==3 and tuple(sorted(set(triangle)))==triangle and
                0<=min(triangle) and max(triangle)<n,"stored link triangle")
        selected|=set(combinations(triangle,2))
    packing=triangles+[(a,b,n) for a,b in matching]
    graph=link|{(v,n) for v in range(n)}
    used=set()
    for triangle in packing:
        boundary=set(combinations(triangle,2))
        require(boundary<=graph and not boundary&used,"stored ambient packing")
        used|=boundary
    require(selected<=graph and {e for e in used if max(e)<n}<=selected,"stored packed outside edge")
    require(all({(a,b),(a,n),(b,n)}&selected for a,b in link),"stored uncovered triangle")
    slack=2*len(packing)-len(selected)
    require(packing and slack>=0 and slack==cert["credit_slack"],"stored budget")
    return (shape,site,*parents),bool(triangles)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rediscover-singletons",action="store_true")
    parser.add_argument("--compare-scratch",type=Path)
    parser.add_argument("--output",type=Path)
    parser.add_argument("--export-domains",type=Path)
    args=parser.parse_args()
    started=time.monotonic();domains={};counts={}
    for shape in SHAPES:
        domain,stats=column_domain(shape)
        require(len(domain)==EXPECTED[shape],"independent domain count: "+shape)
        domains[shape]=set(domain);counts[shape]=stats
    required=json.loads((HERE/"required-singletons.json").read_text())
    jobs=[];required_keys=set()
    for shape in SHAPES:
        require(len(required[shape])==REQUIRED[shape] and len({tuple(r) for r in required[shape]})==REQUIRED[shape],
                "required list count")
        for row in required[shape]:
            require(tuple(row) in domains[shape],"required singleton outside domain")
            site,*parents=row
            key=(shape,site,*parents)
            required_keys.add(key)
            n,edges,ordered,code=full_link(shape,site,parents)
            jobs.append((shape,site,parents,code))
    seen=set();modes=Counter();augmented=[]
    certificates=json.loads((HERE/"singleton-certificates.json").read_text())
    for cert in certificates:
        key,aug=stored_singleton(cert)
        require(key in required_keys and key not in seen,"stored certificate coverage")
        seen.add(key);modes["augmented" if aug else "ordinary"]+=1
        if aug:
            augmented.append(key)
    require(seen==required_keys and len(seen)==54,"certificate list incomplete")
    require(modes=={"ordinary":53,"augmented":1},"singleton mode count")
    require(augmented==[("path3edge",0,1,3,2,4,4)],"unexpected augmented singleton")
    result=dict(verdict="pass",domains=counts,total_site_types=sum(EXPECTED.values()),
                direct_singleton_certificates=len(certificates),required_per_shape=REQUIRED,
                singleton_modes=dict(modes),augmented_type=augmented[0],read_only_default=True,
                caps_used="degree<=11 at universal centers and codegree<=5 only on their incident edges",
                scope="contact-first domain completeness and54 literal positive removals; no mixture arithmetic",
                formal_verification="none; no Lean/Rocq proof")
    if args.rediscover_singletons:
        with tempfile.TemporaryDirectory(prefix="three-missing-singletons-") as directory:
            executable=Path(directory)/"singletons"
            subprocess.run(["c++","-std=c++17","-O3",str(HERE/"singletons.cpp"),"-o",str(executable)],check=True)
            output=subprocess.check_output([str(executable)],input="\n".join(row[3] for row in jobs)+"\n",text=True)
        lines=output.splitlines();require(len(lines)==54,"singleton reconstruction length")
        for job,line in zip(jobs,lines):
            shape,site,parents,code=job
            actual,mode,*values=line.split()
            require(code==actual and mode=="S" and len(values)==3,"positive reconstruction failed")
            verify_singleton(shape,site,parents,*map(int,values))
        result["fresh_singleton_reconstructions"]=54
    if args.compare_scratch:
        for shape in SHAPES:
            source={tuple(map(int,line.split())) for line in (args.compare_scratch/(shape+"-domain")).read_text().splitlines()}
            require(source==domains[shape],"scratch domain differs")
        require(json.loads((args.compare_scratch/"required-singletons.json").read_text())==required,
                "scratch required inputs differ")
        result["scratch_domains_and_required_tuples_match"]=True
    result["file_sha256"]={name:sha256((HERE/name).read_bytes()).hexdigest() for name in
                           ("check.py","singletons.cpp","required-singletons.json","singleton-certificates.json")}
    result["elapsed_seconds"]=round(time.monotonic()-started,3)
    if args.export_domains:
        args.export_domains.write_text(json.dumps({shape:sorted(rows) for shape,rows in domains.items()},indent=2)+"\n")
    text=json.dumps(result,indent=2)+"\n"
    if args.output:
        args.output.write_text(text)
    print(text,end="")


if __name__=="__main__":
    main()
