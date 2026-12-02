"""Check every four-center completion from the three positive component types."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "code"))
from link_census import decode_graph6

POSITIVE = ["HCrfbo{", "J?BF@w{u@s?", "J?Bcv@[MVC?"]
CENTERS = range(4)
PAIRS = list(combinations(CENTERS, 2))


def pair(a,b):
    return (a,b) if a<b else (b,a)


def sides():
    options = set()
    for name in POSITIVE:
        g = decode_graph6(name)
        def neighbors(v):
            return {w for w in range(len(g)) if g[v] >> w & 1}
        for roots in permutations(range(len(g)),3):
            if any(b not in neighbors(a) for a,b in combinations(roots,2)):
                continue
            groups = [neighbors(r) - set(roots) for r in roots]
            tips = set.union(*groups)
            if any(len(C)!=2 for C in groups) or len(tips)!=6:
                raise ValueError("a clique edge lacks its exclusive pair of tips")
            for r in roots:
                common = neighbors(r)
                if sum(b in neighbors(a) for a,b in combinations(common,2))!=1:
                    raise ValueError("a triangle vertex is not a one-edge root")
            private = set(range(len(g))) - set(roots) - tips
            if len(private) not in (0,2):
                raise ValueError("unexpected private order")
            for order in product(*(permutations(C) for C in groups)):
                first = sum(order,())
                def bits(last):
                    v = first + last
                    return tuple(b in neighbors(a) for a,b in combinations(v,2))
                options.add((len(private),min(map(bits,permutations(private)))))
    return [(6+k,set(e for e,b in zip(combinations(range(6+k),2),code) if b))
            for k,code in sorted(options)]


def generators(options):
    index = {(n,frozenset(es)):i for i,(n,es) in enumerate(options)}
    @cache
    def transform(i,order,swaps):
        n,es = options[i]
        first = tuple(2*group+(tip^swaps[j]) for j,group in enumerate(order)
                      for tip in range(2))
        def bits(last):
            labels = first + last
            return tuple(pair(labels[a],labels[b]) in es for a,b in combinations(range(n),2))
        code = min(map(bits, permutations(range(6,n))))
        return index[n,frozenset(e for e,b in zip(combinations(range(n),2),code) if b)]
    turns = []
    for move in range(9):
        centers = list(CENTERS)
        if move >= 6:
            a = move-6
            centers[a],centers[a+1] = centers[a+1],centers[a]
        relabel = []
        for new,old in enumerate(centers):
            before = [v for v in CENTERS if v!=old]
            after = [centers[v] for v in CENTERS if v!=new]
            order = tuple(before.index(v) for v in after)
            swaps = tuple(move<6 and PAIRS[move]==pair(old,v) for v in after)
            relabel.append((old,[transform(i,order,swaps) for i in range(len(options))]))
        turns.append(relabel)
    return turns


def graph(options, row):
    es = set(PAIRS)
    for u,i in enumerate(row):
        n, local = options[i]
        tips = []
        for v in CENTERS:
            if v==u: continue
            start = 4 + 2*PAIRS.index(pair(u,v))
            tips.extend([start,start+1])
        private = range(16+2*u,16+2*u+n-6)
        verts = [*tips,*private]
        es.update((u,v) for v in verts)
        es.update(pair(verts[a],verts[b]) for a,b in local)
    return es


def check_model(options,row,witness):
    es = graph(options,row)
    V = {v for e in es for v in e}
    marked = {e for e in es if e[0]<4}
    groups = [{v for v in V if pair(c,v) in es} for c in CENTERS]
    unseen = {e for e in combinations(sorted(V),2) if e[0]>=4 and all(not set(e)<=s for s in groups)}
    packing = list(map(tuple,witness["packing"]))
    cover = set(map(tuple,witness["cover"]))
    spent = set().union(*(set(combinations(t,2)) for t in packing))
    if (not witness["all_center_spokes"] or not marked or not cover<=es or not spent<=es
            or len(spent)!=3*len(packing) or not spent-marked<=cover or len(cover)>2*len(packing)):
        raise ValueError("invalid local packing or budget")
    for t in combinations(sorted(V),3):
        tri = set(combinations(t,2))
        if tri<=es|unseen and tri&marked and not tri&cover:
            raise ValueError("uncovered marked triangle")
    return len(packing)


def main():
    options = sides()
    turns = generators(options)
    seen = set(); sizes = Counter()
    witnesses = json.loads((HERE / "witnesses.json").read_text())
    for w in witnesses:
        row = tuple(w["model"])
        if row in seen: raise ValueError("repeated orbit")
        sizes[check_model(options,row,w)] += 1
        seen.add(row); todo=[row]
        while todo:
            current=todo.pop()
            for turn in turns:
                nxt=tuple(images[current[old]] for old,images in turn)
                if nxt not in seen:
                    seen.add(nxt);todo.append(nxt)
    if len(seen)!=len(options)**4:
        raise ValueError("incomplete four-center coverage")
    report={"site_types":len(options),"ordered_quadruples":len(seen),
            "positive_certificates":len(witnesses),"packing_sizes":dict(sorted(sizes.items()))}
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    main()
