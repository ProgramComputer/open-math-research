"""Reconstruct the packing/cover proof for an arbitrary bounded six-clique."""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations, permutations
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
C = tuple(range(6))
PAIRS = list(combinations(C, 2))
TRI = [(t, sum(1 << PAIRS.index(e) for e in combinations(t, 2))) for t in combinations(C, 3)]
BLOCK = [[v for v in C if b >> v & 1] for b in range(64)]
EDGES = [sum(1 << PAIRS.index(e) for e in combinations(vertices, 2)) for vertices in BLOCK]
FULL = (1 << 15) - 1
def need(ok, message):
    if not ok:
        raise ValueError(message)


def load(name):
    return json.loads((HERE / name).read_text())


def inventory(core, templates):
    single_missing = tuple(1 << a | 1 << b for a,b in PAIRS if (a,b)!=(0,1))
    representatives = [r[0] for r in core] + [r["blocks"] for r in templates] + [single_missing]
    permutations_of_blocks = [
        [sum(1 << p[v] for v in B) for B in BLOCK] for p in permutations(C)]
    seen = set()
    for family in representatives:
        pairs = 0
        for block in family:
            need(0 < block < 64 and len(BLOCK[block]) >= 2 and not pairs & EDGES[block],
                 "invalid exterior incidence family")
            pairs |= EDGES[block]
        images = {sum(1 << mapping[b] for b in family) for mapping in permutations_of_blocks}
        need(not seen.intersection(images), "duplicate family orbit")
        seen.update(images)

    def count(used, first):
        # Once all blocks of size at least three are chosen, each unused
        # clique edge independently has or lacks its own two-center block.
        total = 1 << (15-used.bit_count())
        for b in range(first,64):
            if len(BLOCK[b]) >= 3 and not used & EDGES[b]:
                total += count(used | EDGES[b], b+1)
        return total
    total = count(0,0)
    need(len(seen) == total, "incomplete exterior incidence census")
    return len(representatives),total


@cache
def clique_packing(mask):
    if not mask:
        return ()
    for t, edges in TRI:
        if edges & mask == edges:
            smaller = clique_packing(mask^edges)
            if smaller is not None:
                return (t,) + smaller
    return None


@cache
def matching_options(edges):
    if not edges:
        return ((0,0),)
    first = edges & -edges
    a,b = PAIRS[first.bit_length()-1]
    ends = (1<<a) | (1<<b)
    smaller = matching_options(edges^first)
    return smaller + tuple((m|first, v|ends) for m,v in smaller if not v & ends)


@cache
def cover(mask):
    if not mask:
        return 0
    a,b = PAIRS[(mask & -mask).bit_length()-1]
    def using(v):
        rest = mask & EDGES[63^(1<<v)]
        return (1<<v) | cover(rest)
    return min((using(a),using(b)),key=int.bit_count)


def check_core(family, picked, packed):
    initial = clique_packing(packed)
    need(initial is not None and initial and picked <= FULL, "invalid initial clique packing")
    unsafe = 0
    for _,edges in TRI:
        if not (edges & picked):
            unsafe |= edges
    need(not packed & unsafe, "an initially spent clique edge lies in an uncovered triangle")
    used = set(e for t in initial for e in combinations(t,2))
    selected = {e for j,e in enumerate(PAIRS) if picked >> j & 1}
    triangles = list(t for t,_ in TRI)
    count = len(initial)
    for ext,block in enumerate(family,6):
        required = EDGES[block] & packed & ~picked
        allowed = EDGES[block] & ~unsafe & ~packed
        def rest(pair):
            return cover(required & EDGES[63^pair[1]])
        choice = min(matching_options(allowed),key=lambda pair: rest(pair).bit_count())
        matched, vertices = choice
        for v in BLOCK[vertices | rest(choice)]:
            selected.add((v,ext))
        for a,b in combinations(BLOCK[block],2):
            triangles.append((a,b,ext))
            if matched >> PAIRS.index((a,b)) & 1:
                edges = {(a,b),(a,ext),(b,ext)}
                need(not edges & used, "overlapping page triangles")
                used.update(edges)
                count += 1
    marked = used - selected
    need(bool(marked) and marked <= set(PAIRS) and len(selected) <= 2*count, "core budget")
    for t in triangles:
        edges = set(combinations(t,2))
        need(not (edges & marked) or bool(edges & selected), "uncovered marked clique edge")
    return 2*count-len(selected)


def signature(family, v):
    return tuple(sorted(b.bit_count()-1 for b in family if b >> v & 1))


def sites(weights):
    """Generate all labeled local graphs up to equal-weight page and private permutations."""
    k = len(weights)
    tag = weights + (0,)*(6-k)
    actions = []
    for p in permutations(C):
        if all(tag[i] == tag[p[i]] for i in C):
            actions.append([1 << PAIRS.index(tuple(sorted((p[a],p[b])))) for a,b in PAIRS])
    seen = set()
    for mask in range(FULL+1):
        if mask in seen:
            continue
        indices = [i for i in range(15) if mask >> i & 1]
        seen.update(sum(row[i] for i in indices) for row in actions)
        degrees = [sum(i in PAIRS[j] for j in indices) for i in C]
        if all(2 <= w+d <= 5 for w,d in zip(weights,degrees)) and 1 not in degrees[k:]:
            yield mask


def boundary_key(weights, free, req):
    groups = sorted(set(weights))
    return tuple((sum(bool(free & (1<<i)) for i,w in enumerate(weights) if w==g),
                  sum(bool(req & (1<<i)) for i,w in enumerate(weights) if w==g),
                  sum(bool(free & req & (1<<i)) for i,w in enumerate(weights) if w==g))
                 for g in groups)


def envelopes(signatures, cxx):
    rows = [(w,m) for w in signatures for m in sites(w)]
    inputs = "".join(" ".join(map(str,(m,len(w),*w)))+"\n" for w,m in rows)
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp)/"profiles"
        subprocess.run([cxx, "-O3", "-std=c++20", HERE.parent/"one-missing-page/site-profiles.cpp",
                        "-o", binary],check=True)
        lines = subprocess.check_output([binary,"--clique-sites"],input=inputs,text=True).splitlines()
    need(len(lines)==len(rows), "missing site profile")
    worst = {w:{} for w in signatures}
    seen = Counter()
    retained = Counter()
    keys = {w: [boundary_key(w,f,q) for f in range(1<<len(w))
                                  for q in range(1<<len(w))] for w in signatures}
    for (w,mask),line in zip(rows,lines):
        m,k,removed,*costs = map(int,line.split())
        need((m,k)==(mask,len(w)), "site identity")
        seen[w] += 1
        if removed:
            need(removed in (1,2) and not costs, "invalid singleton")
            continue
        retained[w] += 1
        n = 1 << k
        need(len(costs)==n*n, "site cost table width")
        # A matching among required, previously unspent spokes saves one
        # credit per edge when the exterior spokes of this center are unmarked.
        ordinary_match = [max(x.bit_count() for x,_ in matching_options(m & EDGES[t]))
                          for t in range(n)]
        for index,full_star in enumerate(costs):
            f,q = divmod(index,n)
            unmarked = ((n-1)^f | q).bit_count() - ordinary_match[f & q]
            key = keys[w][index]
            worst[w][key] = max(worst[w].get(key,-99), min(full_star,unmarked))
    need(all(retained[w] for w in signatures), "empty surviving site signature")
    return worst, [{"contacts":list(w),"types":seen[w],"retained":retained[w]} for w in signatures]


def template_cost(r, worst):
    family = r["blocks"]
    part = set(r["part"])
    need(len(part)==3 and part <= set(C), "invalid balanced cut")
    page = {e:b for b in family for e in combinations(BLOCK[b],2)}
    kept = {tuple(e) for e in r["kept_pages"]}
    need(len(kept)==len(r["kept_pages"]) and kept <= page.keys(), "invalid page packing")
    used = set(kept)
    for t in r["clique_packing"]:
        edges = set(combinations(t,2))
        need(len(t)==3 and len(set(t))==3 and edges <= set(PAIRS) and not edges & used,
             "invalid clique packing")
        used.update(edges)
    req = {b:mask for b,mask in r["requirements"]}
    need(len(req)==len(r["requirements"]) and req.keys() <= set(family)
         and all(not mask & ~b for b,mask in req.items()), "invalid selected page spoke")
    for (a,b),block in page.items():
        if (a in part)!=(b in part):
            need(req.get(block,0) & ((1<<a)|(1<<b)), "uncovered crossing page")
    val = 6-2*(len(kept)+len(r["clique_packing"]))
    for v in C:
        order = sorted((b for b in family if b>>v&1),key=lambda b:(b.bit_count(),b))
        spent = [page[e] for e in kept if v in e]
        need(len(set(spent))==len(spent), "a shared page spoke is packed twice")
        free = sum(1<<j for j,b in enumerate(order) if b not in spent)
        required = sum(1<<j for j,b in enumerate(order) if req.get(b,0)>>v&1)
        w = signature(family,v)
        val += worst[w][boundary_key(w,free,required)]
    need(val == r["upper_deficit"] and val<=0, "six-center budget")
    return val


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cxx",default="c++")
    ap.add_argument("--record",type=Path,help="optional output file")
    args = ap.parse_args()
    core = load("core-certificates.json")
    templates = load("templates.json")
    orbits,labelled = inventory(core,templates)
    core_slack = Counter(check_core(*entry) for entry in core)
    signatures = sorted({signature(r["blocks"],v) for r in templates for v in C})
    worst,counts = envelopes(signatures,args.cxx)
    costs = Counter(template_cost(r,worst) for r in templates)
    report = dict(labelled_families=labelled, orbits=orbits, positive_core=len(core),
                  core_credit_slack={str(k):v for k,v in sorted(core_slack.items())},
                  complete_six_center_templates=len(templates),
                  six_center_upper_costs={str(k):v for k,v in sorted(costs.items())},
                  site_counts=counts, separately_proved_one_missing_page=1)
    data=json.dumps(report,indent=2)+"\n"
    if args.record:
        args.record.write_text(data)
    else:
        need(report==load("results.json"),"recorded counts disagree")
    print(data,end="")


if __name__=="__main__":
    main()
