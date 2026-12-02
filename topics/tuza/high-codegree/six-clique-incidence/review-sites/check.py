"""Standalone read-only general six-clique site audit.

Python3 and C++17 are required. Persistent writes occur only with --output
or --export-retained. All input data are included beside this file.
"""
import argparse
from collections import Counter,defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations,permutations
import json
from pathlib import Path
import subprocess
import tempfile
import time

HERE=Path(__file__).resolve().parent
PAIRS=tuple(combinations(range(6),2))
ENDS=tuple((1<<a)|(1<<b) for a,b in PAIRS)
TOUCH=tuple(sum(1<<j for j,e in enumerate(ENDS) if q&e) for q in range(64))


def require(test,message):
    if not test:
        raise RuntimeError(message)


def g6(n,edges):
    bits=[int((a,b) in edges) for b in range(1,n) for a in range(b)]
    bits += [0]*(-len(bits)%6)
    return chr(63+n)+"".join(chr(63+sum(bits[k+j]<<(5-j) for j in range(6)))
                             for k in range(0,len(bits),6))


def make_link(weights,site):
    k=len(weights)
    require(k<=5 and 0<=site<32768 and sum(weights)<=5,"signature range")
    private_edges=[e for j,e in enumerate(PAIRS) if site>>j&1]
    degree=[sum(v in e for e in private_edges) for v in range(6)]
    require(all(2<=weights[i]+degree[i]<=5 for i in range(k)),"page degree")
    require(all(d!=1 for d in degree[k:]),"private degree")
    live=[i for i in range(6) if i<k or degree[i]]
    lookup={v:5+j for j,v in enumerate(live)}
    edges=set(combinations(range(5),2))
    core=0
    for i,w in enumerate(weights):
        for unused in range(w):
            edges.add((core,lookup[i]))
            core+=1
    edges|={tuple(sorted((lookup[a],lookup[b]))) for a,b in private_edges}
    n=5+len(live)
    require(all(2<=sum(v in e for e in edges)<=5 for v in range(n)),"full-link degree")
    ordered=[(a,b) for b in range(1,n) for a in range(b) if (a,b) in edges]
    return n,edges,ordered,g6(n,edges)


def derive_signatures():
    residual=[(i,b) for i,b in json.loads((HERE/"residual-families.json").read_text())]
    require(len(residual)==42 and len({i for i,b in residual})==42,"upstream residual domain")
    signatures=set()
    for index,blocks in residual:
        occupied=set()
        for b in blocks:
            clique=[v for v in range(6) if b>>v&1]
            pairs=set(combinations(clique,2))
            require(len(clique)>=2 and not occupied & pairs,"invalid block geometry")
            occupied|=pairs
        for center in range(6):
            signature=tuple(sorted(b.bit_count()-1 for b in blocks if b>>center&1))
            require(sum(signature)<=5,"overlapping contact groups")
            signatures.add(signature)
    require(len(signatures)==13,"signature count")
    return sorted(signatures),residual


def independent_domains(signatures):
    data=[]
    hist=[]
    for weights in signatures:
        groups=weights+(0,)*(6-len(weights))
        transforms=[]
        for value in sorted(set(groups)):
            positions=[i for i,v in enumerate(groups) if v==value]
            for a,b in zip(positions,positions[1:]):
                p=list(range(6));p[a],p[b]=p[b],p[a]
                transforms.append([PAIRS.index(tuple(sorted((p[x],p[y])))) for x,y in PAIRS])
        seen=set();representatives=[];labelled=0
        for site in range(32768):
            if site in seen:
                continue
            orbit,queue={site},[site]
            for mask in queue:
                for transform in transforms:
                    image=sum(1<<transform[j] for j in range(15) if mask>>j&1)
                    if image not in orbit:
                        orbit.add(image);queue.append(image)
            seen.update(orbit)
            degree=[sum(bool(site>>j&1) and bool(ENDS[j]>>v&1) for j in range(15)) for v in range(6)]
            k=len(weights)
            if any(not 2<=weights[i]+degree[i]<=5 for i in range(k)) or 1 in degree[k:]:
                continue
            require(site==min(orbit),"noncanonical site")
            representatives.append(site);labelled+=len(orbit)
            n,edges,ordered,code=make_link(weights,site)
            data.append(dict(weights=weights,site=site,graph6=code))
        require(len(seen)==32768,"weighted orbit coverage")
        hist.append(dict(weights=weights,types=len(representatives),labelled=labelled))
    require(len(data)==9057,"site count")
    return data,hist


@lru_cache(None)
def decompose(edges):
    edges=frozenset(edges)
    if not edges:
        return ()
    a,b=min(edges)
    for c in sorted({v for e in edges for v in e}):
        t=tuple(sorted((a,b,c)))
        if len(set(t))==3:
            boundary=set(combinations(t,2))
            if boundary<=edges:
                rest=decompose(frozenset(edges-boundary))
                if rest is not None:
                    return (t,)+rest
    return None


def singleton_check(row,r,m,q):
    n,link,ordered,code=make_link(row["weights"],row["site"])
    require(0<=r<1<<len(ordered) and 0<=m<1<<len(ordered) and 0<=q<1<<n,"singleton mask")
    redges={e for j,e in enumerate(ordered) if r>>j&1}
    medges={e for j,e in enumerate(ordered) if m>>j&1}
    triangles=decompose(frozenset(redges))
    require(triangles is not None and not redges&medges,"singleton R/M collision")
    ends=[v for e in medges for v in e]
    require(len(ends)==len(set(ends)),"singleton nonmatching")
    selected=redges|medges|{(v,n) for v in range(n) if q>>v&1}
    packing=list(triangles)+[(a,b,n) for a,b in medges]
    graph=link|{(v,n) for v in range(n)}
    used=set()
    for t in packing:
        boundary=set(combinations(t,2))
        require(boundary<=graph and not boundary&used,"singleton invalid packing")
        used|=boundary
    require({e for e in used if max(e)<n}<=selected,"singleton outside edge")
    require(all({(a,b),(a,n),(b,n)}&selected for a,b in link),"singleton uncovered triangle")
    require(len(selected)<=2*len(packing) and packing,"singleton budget")
    return dict(weights=row["weights"],site=row["site"],graph6=code,
                triangles=[list(t) for t in triangles],matching=[list(e) for e in sorted(medges)],
                cover=[v for v in range(n) if q>>v&1])


def all_matchings():
    result=[]
    for mask in range(32768):
        vertices=0
        for j,end in enumerate(ENDS):
            if mask>>j&1:
                if vertices&end:
                    break
                vertices|=end
        else:
            result.append((mask,vertices,mask.bit_count()))
    require(len(result)==76,"matching universe")
    return result


MATCHINGS=all_matchings()


@lru_cache(None)
def maximum_matching(site,available):
    return max(size for m,vertices,size in MATCHINGS if not m&~site and not vertices&~available)


@lru_cache(None)
def triangle_union_valid(mask):
    return decompose(frozenset(e for j,e in enumerate(PAIRS) if mask>>j&1)) is not None


def profile_check(site,k,free,required,old,cost,partial,r,m,q):
    pages=(1<<k)-1
    actual=pages
    for j,end in enumerate(ENDS):
        if site>>j&1:
            actual|=end
    require(0<=r<32768 and 0<=m<32768 and 0<=q<64,"site mask range")
    require(not (r|m)&~site and not r&m,"site packed edge")
    match=[v for v in MATCHINGS if v[0]==m]
    require(len(match)==1,"site not a matching")
    vertices=match[0][1]
    alternate=((pages^free)|required).bit_count()-maximum_matching(site,free&required)
    require(cost==min(old,alternate),"incorrect minimum price")
    if partial:
        require(partial==1 and r==0 and q==(pages^free)|required,"partial selection")
        require(not vertices&~(free&required),"partial matching uses unavailable spoke")
        require(cost==q.bit_count()-m.bit_count(),"partial budget")
    else:
        require(triangle_union_valid(r),"full-star R packing")
        require(not q&~actual and not vertices&(pages^free),"full-star vertex availability")
        require(q&required==required,"full-star omits required selection")
        require(not (site&~(r|m))&~TOUCH[q],"full-star uncovered exterior triangle")
        require(cost==r.bit_count()//3+q.bit_count()-m.bit_count(),"full-star budget")


def envelopes(signatures,rows):
    answer=[]
    for w in signatures:
        k=len(w);limit=1<<k
        maps=[]
        for p in permutations(range(k)):
            if all(w[i]==w[p[i]] for i in range(k)):
                image=[sum(1<<p[i] for i in range(k) if mask>>i&1) for mask in range(limit)]
                maps.append([a*limit+b for a in image for b in image])
        envelope=[-99]*(limit*limit)
        for table in rows[w]:
            for mapping in maps:
                for state,index in enumerate(mapping):
                    envelope[state]=max(envelope[state],table[index])
        answer.append(dict(weights=w,cost=envelope))
    frozen=[dict(weights=tuple(row["weights"]),cost=row["cost"])
            for row in json.loads((HERE/"upper-envelopes.json").read_text())]
    require(answer==frozen,"stored upper envelope differs")
    return answer


def stored_singleton(cert):
    weights,site=tuple(cert["weights"]),cert["site"]
    n,link,ordered,code=make_link(weights,site)
    require(code==cert["graph6"],"stored singleton graph identity")
    triangles=[tuple(t) for t in cert["triangles"]]
    matching=[tuple(e) for e in cert["matching"]]
    q=cert["cover"]
    require(len(q)==len(set(q)) and all(type(v) is int and 0<=v<n for v in q),"stored singleton cover")
    ends=[v for e in matching for v in e]
    require(len(ends)==len(set(ends)) and all(len(e)==2 and e[0]<e[1] and e in link for e in matching),
            "stored singleton matching")
    selected=set(matching)|{(v,n) for v in q}
    for t in triangles:
        require(len(t)==3 and tuple(sorted(set(t)))==t,"stored singleton triangle")
        selected|=set(combinations(t,2))
    graph=link|{(v,n) for v in range(n)}
    packing=triangles+[(a,b,n) for a,b in matching]
    used=set()
    for t in packing:
        boundary=set(combinations(t,2))
        require(boundary<=graph and not boundary&used,"stored singleton ambient packing")
        used|=boundary
    require(selected<=graph and {e for e in used if max(e)<n}<=selected,"stored singleton outside edge")
    require(all({(a,b),(a,n),(b,n)}&selected for a,b in link),"stored singleton uncovered triangle")
    require(len(selected)<=2*len(packing) and packing,"stored singleton budget")
    return (weights,site),1 if not triangles else 2


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rediscover-singletons",action="store_true")
    parser.add_argument("--output",type=Path)
    parser.add_argument("--export-retained",type=Path)
    args=parser.parse_args()
    started=time.monotonic()
    signatures,residual=derive_signatures()
    domain,hist=independent_domains(signatures)
    lookup={(row["weights"],row["site"]):row for row in domain}
    require(len(lookup)==9057,"duplicate weighted type")
    removed={};removals=Counter()
    for cert in json.loads((HERE/"singleton-certificates.json").read_text()):
        key,kind=stored_singleton(cert)
        require(key in lookup and key not in removed,"singleton classification identity")
        removed[key]=kind;removals[kind]+=1
    require(len(removed)==5582,"positive singleton count")
    retained=[row for row in domain if (row["weights"],row["site"]) not in removed]
    require(len(retained)==3475,"retained count")
    input_lines=[];expected=[]
    for index,row in enumerate(domain):
        key=(row["weights"],row["site"])
        drop=removed.get(key,0)
        if drop and not args.rediscover_singletons:
            continue
        input_lines.append(f"{index} {row['graph6']} {row['site']} {len(row['weights'])} {drop}")
        expected.append((index,row,drop))
    with tempfile.TemporaryDirectory(prefix="six-clique-sites-") as directory:
        executable=Path(directory)/"reconstruct"
        subprocess.run(["c++","-std=c++17","-O3",str(HERE/"reconstruct.cpp"),
                        "-o",str(executable)],check=True)
        output=subprocess.check_output([str(executable)],input="\n".join(input_lines)+"\n",text=True)
    outputs=output.splitlines()
    require(len(outputs)==len(expected),"reconstruction output length")
    tables=defaultdict(list);modes=Counter();coordinates=0;rediscovered=0
    for line,(index,row,drop) in zip(outputs,expected):
        ident,mode,*rest=line.split()
        require(int(ident)==index,"reconstruction output identity")
        values=list(map(int,rest))
        w,m=row["weights"],row["site"];k=len(w);limit=1<<k
        if mode=="S":
            require(drop and len(values)==3,"reconstructed singleton row")
            singleton_check(row,*values)
            require((1 if values[0]==0 else 2)==drop,"reconstructed singleton class")
            rediscovered+=1
        else:
            require(mode=="P" and not drop and len(values)==6*limit*limit,"profile row")
            mixed=[]
            for state in range(limit*limit):
                old,cost,partial,r,matching,q=values[6*state:6*state+6]
                free,required=divmod(state,limit)
                profile_check(m,k,free,required,old,cost,partial,r,matching,q)
                mixed.append(cost);modes[partial]+=1
            coordinates+=limit*limit;tables[w].append(mixed)
    require(coordinates==464083,"boundary coordinate count")
    if args.rediscover_singletons:
        require(rediscovered==5582,"rediscovery count")
    upper=envelopes(signatures,tables)
    result=dict(verdict="pass",signatures=len(signatures),site_types=len(domain),domain_histogram=hist,
                singleton_certificates=len(removed),singleton_modes=dict(removals),retained_sites=len(retained),
                directly_checked_profile_coordinates=coordinates,selected_profile_modes=dict(modes),
                all_labelled_upper_envelopes_match=True,read_only_default=True,
                independence_scope="conservative retained set; every exclusion and every local price has a positive witness",
                formal_verification="none; no Lean/Rocq proof")
    if args.rediscover_singletons:
        result["fresh_singleton_reconstructions"]=rediscovered
    result["file_sha256"]={name:sha256((HERE/name).read_bytes()).hexdigest() for name in
                           ("check.py","reconstruct.cpp","residual-families.json",
                            "singleton-certificates.json","upper-envelopes.json")}
    result["elapsed_seconds"]=round(time.monotonic()-started,3)
    if args.export_retained:
        args.export_retained.write_text(json.dumps(retained,indent=2)+"\n")
    text=json.dumps(result,indent=2)+"\n"
    if args.output:
        args.output.write_text(text)
    print(text,end="")


if __name__=="__main__":
    main()
