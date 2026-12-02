"""Standalone read-only incidence census and550 reconstructed positive reductions.

Default requires only Python3; --audit-search additionally requires C++17.
Only --output and --export-certificates request persistent writes.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
EDGES = tuple(combinations(range(6),2))
FULL = (1<<15)-1
VERTICES = {b:tuple(v for v in range(6) if b>>v&1) for b in range(64)}
PAIR_MASK = {b:sum(1<<EDGES.index(e) for e in combinations(VERTICES[b],2))
             for b in range(64)}
TRIANGLES = tuple((t,sum(1<<EDGES.index(e) for e in combinations(t,2)))
                  for t in combinations(range(6),3))


def require(test,message):
    if not test:
        raise RuntimeError(message)


def independent_families():
    # At the first undecided clique pair either no exterior vertex contains
    # it, or exactly one exterior vertex has one of the16 possible blocks
    # containing its endpoints. A chosen block simultaneously decides all
    # of its pairs. This differs from choosing all large blocks first.
    possible = [[b for b in range(64) if PAIR_MASK[b]>>j&1] for j in range(15)]
    families = set()
    leaves = 0
    def visit(available,blocks):
        nonlocal leaves
        if not available:
            leaves += 1
            family = tuple(sorted(blocks))
            require(family not in families,"duplicate independently generated family")
            families.add(family)
            return
        bit = available & -available
        j = bit.bit_length()-1
        visit(available^bit,blocks)
        for block in possible[j]:
            mask = PAIR_MASK[block]
            if mask & available == mask:
                visit(available^mask,blocks+(block,))
    visit(FULL,())
    require(leaves==len(families)==185521,"labelled family count")
    return families


def independent_orbits(families):
    # Closure under five adjacent transpositions generates S6. No720-entry
    # permutation table or producer canonical labels are used.
    transforms=[]
    for a in range(5):
        mapping=[]
        for block in range(64):
            first,second=(block>>a)&1,(block>>(a+1))&1
            mapping.append(block^((1<<a)|(1<<(a+1))) if first!=second else block)
        transforms.append(mapping)
    unseen=set(families)
    canonical={}
    sizes={}
    while unseen:
        seed=min(unseen)
        orbit,queue={seed},[seed]
        for family in queue:
            for mapping in transforms:
                image=tuple(sorted(mapping[b] for b in family))
                require(image in families,"permutation leaves geometric domain")
                if image not in orbit:
                    orbit.add(image)
                    queue.append(image)
        require(orbit<=unseen,"overlapping independent orbits")
        representative=min(orbit)
        sizes[representative]=len(orbit)
        canonical.update({f:representative for f in orbit})
        unseen-=orbit
    require(len(sizes)==592,"orbit count")
    return canonical,sizes


def edge_set(mask):
    require(type(mask) is int and 0<=mask<=FULL,"clique edge-mask range")
    return {e for j,e in enumerate(EDGES) if mask>>j&1}


@lru_cache(None)
def unpack(mask):
    if not mask:
        return ()
    bit=mask&-mask
    for t,tm in TRIANGLES:
        if tm&bit and tm&mask==tm:
            rest=unpack(mask^tm)
            if rest is not None:
                return (t,)+rest
    return None


TOUCH = {vertices:sum(1<<j for j,(a,b) in enumerate(EDGES)
                      if vertices&(1<<a|1<<b)) for vertices in range(64)}


@lru_cache(None)
def minimum_cover(mask):
    if not mask:
        return 0
    a,b=EDGES[(mask&-mask).bit_length()-1]
    left=(1<<a)|minimum_cover(mask&~TOUCH[1<<a])
    right=(1<<b)|minimum_cover(mask&~TOUCH[1<<b])
    return min((left,right),key=lambda q:(q.bit_count(),q))


def matchings():
    result=[]
    def visit(available,mask,vertices):
        if not available:
            result.append((mask,vertices))
            return
        bit=available&-available
        a=bit.bit_length()-1
        rest=available^bit
        visit(rest,mask,vertices)
        for b in range(a+1,6):
            if rest>>b&1:
                edge=1<<EDGES.index((a,b))
                visit(rest^(1<<b),mask|edge,vertices|bit|(1<<b))
    visit(63,0,0)
    require(len(result)==76,"six-vertex matching count")
    return result


MATCHINGS=matchings()


def reconstruct(family,core):
    x,a=core
    edge_set(x)
    edge_set(a)
    core_packing=unpack(a)
    require(core_packing is not None and core_packing,"invalid core packing")
    unsafe=0
    for t,tm in TRIANGLES:
        if not tm&x:
            unsafe|=tm
    safe=FULL^unsafe
    require(not a&unsafe,"packed core edge in uncovered core triangle")
    budget=2*len(core_packing)-x.bit_count()
    require(budget>=0,"negative core budget")
    packing=list(core_packing)
    selected=edge_set(x)
    marked=edge_set(a&~x)
    blocks=[]
    total=0
    for i,block in enumerate(family):
        required=PAIR_MASK[block]&a&~x
        allowed=PAIR_MASK[block]&safe&~a
        choices=[]
        for matching,vertices in MATCHINGS:
            if matching&~allowed:
                continue
            q=minimum_cover(required&~TOUCH[vertices])
            choices.append((q.bit_count(),matching,q,vertices))
        cost,matching,q,vertices=min(choices)
        require(not q&~block and not vertices&~block,"spoke outside exterior block")
        page=6+i
        for c,d in edge_set(matching):
            packing.append((c,d,page))
        selected|={(v,page) for v in VERTICES[vertices|q]}
        marked|=edge_set(matching&~x)
        total+=cost
        blocks.append(dict(block=block,matching=sorted(edge_set(matching)),
                           cover=list(VERTICES[q]),vertex=page))
    require(total<=budget,"exterior charge exceeds core budget")
    return dict(family=list(family),packing=[list(t) for t in packing],
                selected=[list(e) for e in sorted(selected)],
                marked=[list(e) for e in sorted(marked)],blocks=blocks,
                core_surplus=budget,charged_spokes=total)


def verify_literal(cert):
    family=cert["family"]
    require(all(2<=b.bit_count()<=6 for b in family),"bad exterior block")
    occupied=0
    for block in family:
        require(not occupied&PAIR_MASK[block],"two exterior blocks share a clique pair")
        occupied|=PAIR_MASK[block]
    selected={tuple(e) for e in cert["selected"]}
    marked={tuple(e) for e in cert["marked"]}
    require(marked and marked<=set(EDGES),"marked set is not nonempty clique edges")
    graph=set(EDGES)
    for i,block in enumerate(family):
        graph|={(v,6+i) for v in VERTICES[block]}
    # Add one singleton-incidence vertex at each core vertex and one with
    # no core incidence. Saturate all edges invisible to the clique profile.
    # This upper graph need not satisfy the book bound on its other edges.
    start=6+len(family)
    graph|={(v,start+v) for v in range(6)}
    total_vertices=start+7
    graph|=set(combinations(range(6,total_vertices),2))
    require(selected<=graph,"selected nonedge")
    used=set()
    for triangle in cert["packing"]:
        t=tuple(triangle)
        require(len(t)==3 and tuple(sorted(set(t)))==t,"bad literal triangle")
        boundary=set(combinations(t,2))
        require(boundary<=graph and not boundary&used,"packing collision or nontriangle")
        used|=boundary
    require(used-marked<=selected,"packed edge outside marked set is not selected")
    require(len(selected)<=2*len(cert["packing"]),"literal reduction budget")
    # Directly check every triangle on every marked edge in this maximal
    # graph, independently of the producer's per-block cost calculation.
    for a,b in marked:
        for c in range(total_vertices):
            if c in (a,b):
                continue
            boundary={tuple(sorted(e)) for e in ((a,b),(a,c),(b,c))}
            if boundary<=graph:
                require(bool(boundary&selected),"uncovered marked-edge triangle")
    return 2*len(cert["packing"])-len(selected)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-search",action="store_true")
    parser.add_argument("--output",type=Path)
    parser.add_argument("--export-certificates",type=Path)
    args=parser.parse_args()
    started=time.monotonic()
    families=independent_families()
    canonical,sizes=independent_orbits(families)
    profiles=json.loads((HERE/"profiles.json").read_text())
    require(len(profiles)==592,"profile-table length")
    seen=set()
    certificates=[]
    residual=[]
    slack=Counter()
    missing_hist=Counter()
    positive_labelled=0
    for index,(blocks,weight,missing,core) in enumerate(profiles):
        family=tuple(blocks)
        require(family==tuple(sorted(set(family))) and family in families,"unknown profile")
        representative=canonical[family]
        require(representative not in seen,"duplicate profile orbit")
        seen.add(representative)
        require(weight==sizes[representative],"incorrect profile orbit weight")
        actual_missing=15-sum(PAIR_MASK[b].bit_count() for b in family)
        require(missing==actual_missing,"incorrect unpaged-pair count")
        missing_hist[missing]+=1
        if core is None:
            residual.append(index)
        else:
            require(len(core)==2,"compact core-certificate length")
            cert=reconstruct(family,core)
            slack[verify_literal(cert)]+=1
            cert["profile_index"]=index
            cert["canonical"]=list(representative)
            certificates.append(cert)
            positive_labelled+=weight
    require(seen==set(sizes),"profile orbit list incomplete")
    require(len(certificates)==550 and len(residual)==42,"screen counts")
    result=dict(verdict="pass",labelled_families=len(families),orbits=len(sizes),
                positive_orbits=len(certificates),positive_labelled_families=positive_labelled,
                residual_orbits=len(residual),residual_labelled_families=len(families)-positive_labelled,
                positive_literal_certificates_checked=len(certificates),
                credit_slack_histogram=dict(sorted(slack.items())),
                orbit_histogram_by_unpaged_pairs=dict(sorted(missing_hist.items())),
                singleton_and_invisible_edges_saturated=True,
                independent_orbit_method="first undecided pair, adjacent transposition closure",
                read_only_default=True,
                residual_scope="only this construction; no general irreducibility assertion",
                formal_verification="none; no Lean/Rocq proof")
    if args.audit_search:
        lines=[str(len(blocks))+" "+" ".join(map(str,blocks)) for blocks,w,m,core in profiles]
        with tempfile.TemporaryDirectory(prefix="six-clique-review-") as directory:
            executable=Path(directory)/"search"
            subprocess.run(["c++","-std=c++17","-O3",str(HERE/"search.cpp"),
                            "-o",str(executable)],check=True)
            fresh=subprocess.run([str(executable)],input="\n".join(lines)+"\n",
                                 text=True,capture_output=True,check=True)
        statuses=list(map(int,fresh.stdout.split()))
        expected=[int(core is not None) for b,w,m,core in profiles]
        require(statuses==expected,"independent search statuses differ")
        result["independent_search"]=dict(metadata=fresh.stderr.strip(),
                                          positive=sum(statuses),residual=len(statuses)-sum(statuses),
                                          extra_cases=0)
    result["file_sha256"]={name:sha256((HERE/name).read_bytes()).hexdigest()
                           for name in ("check.py","search.cpp","profiles.json")}
    result["elapsed_seconds"]=round(time.monotonic()-started,3)
    if args.export_certificates:
        args.export_certificates.write_text(json.dumps(certificates,indent=2)+"\n")
    text=json.dumps(result,indent=2)+"\n"
    if args.output:
        args.output.write_text(text)
    print(text,end="")


if __name__=="__main__":
    main()
