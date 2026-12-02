"""Check the codegree-four independent-neighborhood theorem."""
import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations, product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CERT = HERE / "certificates"
sys.path.insert(0, str(HERE.parent / "code"))
from link_census import decode_graph6

CHOSEN = {"J?B@xzoyEo?":(0,5), "J?bFF`wN?{?":(0,4)}
EDGE_POSITIONS = list(combinations(range(9),2))


def normalize(edges, first, second, private):
    # The numbering of the six tips is supplied by the central edges.
    # The three exclusive neighbors may be relabelled independently.
    def vector(last):
        seq = (*first,*second,*last)
        return tuple(tuple(sorted((seq[a],seq[b]))) in edges for a,b in EDGE_POSITIONS)
    return min(map(vector,permutations(private)))


def model_coverage(glues):
    library = [set(map(tuple,e)) for e in json.loads((CERT / "model-sides.json").read_text())]
    lookup = {tuple(edge in es for edge in EDGE_POSITIONS):i for i,es in enumerate(library)}
    if len(lookup) != len(library): raise ValueError("duplicate side encodings")
    certs = json.loads((CERT / "positive-witnesses.json").read_text())["certificates_by_triple"]
    relabel = {}
    for i,es in enumerate(library):
        for p in permutations(range(3)):
            for q in permutations(range(3)):
                new = normalize(es,p,[3+j for j in q],range(6,9))
                relabel[i,p,q] = lookup[new]
    supplied = {}
    for key in certs:
        a,b,c = map(int,key.split(","))
        for p,q,r in product(permutations(range(3)), repeat=3):
            supplied[relabel[a,p,q],relabel[b,p,r],relabel[c,q,r]] = key
    domain = set()
    for row in glues:
        a, r, b, s, *perm = row.split()
        r,s = int(r),int(s)
        p = tuple(map(int,perm))
        if len(p)!=4 or set(p)!=set(range(4)): raise ValueError("unexpected residual root")
        domain.add((a,r,b,s,p))
        domain.add((b,s,a,r,tuple(p.index(i) for i in range(4))))
    names = {a for a,r,b,s,p in domain}
    if names != set(CHOSEN): raise ValueError("unexpected surviving types")
    graphs = {name:decode_graph6(name) for name in names}
    nbr = {(name,i):tuple(j for j in range(len(g)) if g[i]>>j&1)
           for name,g in graphs.items() for i in range(len(g))}
    if any(len(g)!=11 for g in graphs.values()) or any(len(c)!=4 for c in nbr.values()):
        raise ValueError("survivors must have eleven vertices and be four-regular")
    for name,g in graphs.items():
        if any(g[i]&g[j] for i in range(11) for j in nbr[name,i]):
            raise ValueError("a triangle in a surviving link changes the core")
    pointed = defaultdict(list)
    oriented = defaultdict(list)
    for a,r,b,s,p in domain:
        matched = tuple(zip(nbr[a,r],(nbr[b,s][i] for i in p)))
        for v,w in matched:
            first,second = zip(*((i,j) for i,j in matched if i!=v))
            oriented[a,r,v].append((b,s,w,first,second))
            pointed[a,r,v,b,s,w].append((first,second))

    @cache
    def side(name,r,v,first,second):
        if v not in nbr[name,r] or set(first)!=set(nbr[name,r])-{v} or set(second)!=set(nbr[name,v])-{r}:
            raise ValueError("incorrect ordered tip groups")
        private = set(range(11))-{r,v,*first,*second}
        if len(private)!=3: raise ValueError("private vertices overlap")
        es = {(i,j) for i,j in combinations(range(11),2) if graphs[name][i]>>j&1}
        return lookup[normalize(es,first,second,private)]

    counts = {}; used = {}
    for a,(r,v) in CHOSEN.items():
        count = 0; representatives = set()
        for b,s,w,x,y in oriented[a,r,v]:
            for c,h,k,z,l in oriented[a,v,r]:
                for m,n in pointed[b,w,s,c,k,h]:
                    triple = (side(a,r,v,x,z),side(b,s,w,y,m),side(c,h,k,l,n))
                    if triple not in supplied: raise ValueError(("uncovered model",triple))
                    representatives.add(supplied[triple])
                    count += 1
        if not count: raise ValueError("empty fixed-angle domain")
        counts[a] = count; used[a] = len(representatives)
    return {"surviving_graph6":sorted(names),"unordered_root_maps":len(glues),
            "oriented_root_maps":len(domain),"fixed_angle_labelled_models":counts,
            "representatives_used":used,"checked_certificates":len(certs)}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--geng",type=Path,required=True)
    ap.add_argument("--record",type=Path)
    ap.add_argument("--cxx",default="c++")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        def compile_stage(src):
            dest = Path(tmp)/src.stem
            subprocess.run([args.cxx,"-std=c++20","-O3",str(src),"-o",str(dest)],check=True)
            return dest
        catalogue = compile_stage(HERE.parent / "path-isolate" / "link-catalogue.cpp")
        check = compile_stage(HERE / "compatibility.cpp")
        counts = []; retained = []
        for n in range(3,12):
            batch = subprocess.check_output([str(args.geng.resolve()),"-cq","-d2","-D4",str(n)])
            r = subprocess.run([str(catalogue),"--independent"],input=batch,
                               capture_output=True,check=True)
            counts.append(len(batch.splitlines()))
            retained.extend(r.stdout.decode().splitlines())
        r = subprocess.run([str(check)],input="\n".join(retained)+"\n",
                           text=True,capture_output=True,check=True)
    report = {"geng_counts_by_order_3_to_11":counts,"initial_types":len(retained),
              "compatibility_trace":r.stderr.splitlines(),**model_coverage(r.stdout.splitlines())}
    subprocess.run([sys.executable,str(CERT/"check.py")],check=True,stdout=subprocess.DEVNULL)
    data = json.dumps(report,indent=2)+"\n"
    if args.record:
        args.record.write_text(data)
    elif report!=json.loads((HERE/"results.json").read_text()):
        raise ValueError("verification summary changed")
    print(data,end="")


if __name__=="__main__":
    main()
