"""Read-only independent pricing, weighted arithmetic and ambient transfer audit.

The separate contact-first reviewer supplies domains, never price values.
Only --output requests a persistent write. Python standard library + C++20.
"""
import argparse
from collections import Counter
from hashlib import sha256
import importlib.util
from itertools import combinations, permutations
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
# During scratch work the producer package is a sibling of our directory.
PACKAGE = HERE.parent if (HERE.parent / "mixtures.json").exists() else HERE.parent / "three-missing-package"
SITES = PACKAGE / "review-sites"
PAIRS = tuple(combinations(range(5), 2))
SHAPES = {"triangle": ((0, 1), (0, 2), (1, 2)),
          "path4": ((0, 1), (1, 2), (2, 3)),
          "path3edge": ((0, 1), (1, 2), (3, 4))}
EXPECTED = {"triangle": (4353, 138, 136, 19), "path4": (22472, 24, 23, 11),
            "path3edge": (32175, 32, 30, 24)}


def need(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def edge(a, b):
    return tuple(sorted((a, b)))


def boundary(t):
    return {edge(a, b) for a, b in combinations(t, 2)}


def literal_certificate(graph, marked, packing, selected):
    used = set()
    for t in packing:
        need(len(t) == 3 and len(set(t)) == 3, "triangle vertices")
        es = boundary(t)
        need(es <= graph and not es & used, "literal packing collision")
        used |= es
    need(selected <= graph and used - marked <= selected, "unselected spent unmarked edge")
    vertices = sorted({v for e in graph for v in e})
    for t in combinations(vertices, 3):
        es = boundary(t)
        if es <= graph and es & marked:
            need(es & selected, "uncovered marked ambient triangle")
    return len(selected) - 2 * len(packing)


def coefficients(instance):
    name = instance["shape"]
    missing = set(SHAPES[name])
    n = max(v for e in missing for v in e) + 1
    s = 7 - n
    need(s == instance["centers"], "center number")
    need(set(map(tuple, instance["missing"])) == {(s+a, s+b) for a,b in missing}, "missing edges")
    core = set(combinations(range(7), 2)) - set(map(tuple, instance["missing"]))
    marked = {e for e in core if min(e) < s}
    autos = [h for h in permutations(range(n))
             if {edge(h[a], h[b]) for a,b in missing} == missing]
    terms = Counter()
    # Each actual center is checked separately against the complete cyclic
    # assignment sum, rather than assuming the normalization by s.
    by_actual = [Counter() for _ in range(s)]
    base = denominator = instances_weight = summed_core = 0
    for row in instance["templates"]:
        w = row["multiplicity"]
        need(type(w) is int and w > 0, "positive integer multiplicity")
        selected = set(map(tuple, row["selected"]))
        need(len(selected) == len(row["selected"]), "duplicate selected core edge")
        packing = row["packing"]
        d = literal_certificate(core, marked, packing, selected)
        spent = set().union(*(boundary(t) for t in packing))
        for h in autos:
            denominator += w
            base += w * d
            for r in range(s):
                f = sum(1 << h[b] for b in range(n) if (r,s+b) not in spent)
                q = sum(1 << h[b] for b in range(n) if (r,s+b) not in selected)
                terms[f,q] += w
            for shift in range(s):
                image = {r: (r+shift)%s for r in range(s)}
                image.update({s+b: s+h[b] for b in range(n)})
                transformed_s = [tuple(image[v] for v in t) for t in packing]
                transformed_x = {edge(image[a],image[b]) for a,b in selected}
                need(literal_certificate(core,marked,transformed_s,transformed_x) == d,
                     "transformed core deficit")
                instances_weight += w
                summed_core += w*d
                for r in range(s):
                    f = sum(1 << h[b] for b in range(n) if (r,s+b) not in spent)
                    q = sum(1 << h[b] for b in range(n) if (r,s+b) not in selected)
                    by_actual[(r+shift)%s][f,q] += w
    need(all(c == terms for c in by_actual), "cyclic averaging coefficient identity")
    need(sum(terms.values()) == s*denominator and instances_weight == s*denominator,
         "total weighted normalization")
    need(summed_core == s*base, "core normalization")
    # A common tip permutation only reindexes the summed coefficient table.
    for h in autos:
        transform = lambda a: sum(1<<h[v] for v in range(n) if a>>v&1)
        need(Counter({(transform(f),transform(q)):w for (f,q),w in terms.items()}) == terms,
             "tip-group invariance")
    return n,s,core,marked,autos,denominator,base,sorted(terms.items())


def run_prices(binary, n, base, terms, sites, emit=False):
    lines = [f"{n} {base} {len(terms)}"]
    lines += [f"{f} {q} {w}" for (f,q),w in terms]
    lines += [" ".join(map(str,(site[0],int(emit),*site[1:]))) for site in sites]
    proc = subprocess.run([str(binary)], input="\n".join(lines)+"\n", text=True,
                          capture_output=True, check=True)
    rows = [list(map(int,line.split())) for line in proc.stdout.splitlines()]
    need(len(rows) == len(sites), "price output length")
    stats = list(map(int,proc.stderr.split()))
    need(len(stats) == 4 and stats[0] == len(terms)*len(sites) and stats[0] == sum(stats[1:3]),
         "direct local recipe count")
    return rows,stats


def decode_recipe(row, terms):
    need(len(row) == 1+6*len(terms), "emitted recipe size")
    return {state: tuple(row[1+6*i:7+6*i]) for i,(state,weight) in enumerate(terms)}


def local_expand(center, s, parents, recipe, positions):
    cost,mode,code,m,q,t = recipe
    packing = []
    selected = set()
    for b in range(len(parents)):
        digit = code%6
        code //= 6
        if digit:
            p = positions[digit-1]
            packing.append((center,s+b,p))
            selected.add(edge(s+b,p))
    for j,(a,b) in enumerate(PAIRS):
        if m>>j&1:
            packing.append((center,positions[a],positions[b]))
            selected.add(edge(positions[a],positions[b]))
    while t:
        first = t&-t
        candidates = []
        for tri in combinations(range(5),3):
            mask = sum(1<<PAIRS.index((a,b)) for a,b in combinations(tri,2))
            if mask&first and mask&t == mask:
                candidates.append((tri,mask))
        need(candidates, "Python triangle union reconstruction")
        tri,mask = candidates[0]
        actual = tuple(positions[p] for p in tri)
        packing.append(actual)
        selected |= boundary(actual)
        t ^= mask
    selected |= {edge(center,positions[p]) for p in range(5) if q>>p&1}
    return packing,selected,mode


def ambient_probes(instance, data, sites, recipes):
    n,s,core,marked,autos,D,base,terms = data
    candidates = []
    for j,site in enumerate(sites):
        candidates.append([j]*s)
    candidates += [[(i+j)%len(sites) for i in range(s)] for j in range(len(sites))]
    bests = []
    for assignment in candidates:
        graph = set(core)
        active = []
        for i,j in enumerate(assignment):
            g,*parents = sites[j]
            positions = list(range(7+5*i,12+5*i))
            live = {p for p in range(5) if any(mask>>p&1 for mask in parents)
                    or any(g>>k&1 and p in e for k,e in enumerate(PAIRS))}
            active.append(live)
            graph |= {edge(i,positions[p]) for p in live}
            for b,mask in enumerate(parents):
                graph |= {edge(s+b,positions[p]) for p in range(5) if mask>>p&1}
            graph |= {edge(positions[a],positions[b]) for k,(a,b) in enumerate(PAIRS) if g>>k&1}
        # Maximal adversarial invisible edges between exterior sites. They
        # cannot create a triangle on a marked center edge.
        graph |= {edge(7+5*i+a,7+5*j+b) for i,j in combinations(range(s),2)
                  for a in range(5) for b in range(5)}
        best = 999
        weighted_sum = total_weight = 0
        for row in instance["templates"]:
            w = row["multiplicity"]
            spent = set().union(*(boundary(t) for t in row["packing"]))
            selected_core = set(map(tuple,row["selected"]))
            for h in autos:
                for shift in range(s):
                    image = {r:(r+shift)%s for r in range(s)}
                    image.update({s+b:s+h[b] for b in range(n)})
                    packing = [tuple(image[v] for v in t) for t in row["packing"]]
                    selected = {edge(image[a],image[b]) for a,b in selected_core}
                    fset = set(marked)
                    predicted = len(selected)-2*len(packing)
                    for r in range(s):
                        i = (r+shift)%s
                        f = sum(1<<h[b] for b in range(n) if (r,s+b) not in spent)
                        q = sum(1<<h[b] for b in range(n) if (r,s+b) not in selected_core)
                        recipe = recipes[assignment[i]][f,q]
                        p,x,mode = local_expand(i,s,sites[assignment[i]][1:],recipe,
                                               list(range(7+5*i,12+5*i)))
                        packing += p
                        need(not selected & x, "overlapping selected pieces")
                        selected |= x
                        predicted += recipe[0]
                        if mode == 1:
                            fset |= {edge(i,7+5*i+a) for a in active[i]}
                    actual = literal_certificate(graph,fset,packing,selected)
                    need(actual == predicted and packing and fset, "expanded global cost")
                    best = min(best,actual)
                    total_weight += w
                    weighted_sum += w*actual
        numerator_sum = sum(base+sum(weight*recipes[assignment[i]][state][0]
                                    for state,weight in terms) for i in range(s))
        need(weighted_sum == numerator_sum and total_weight == s*D,
             "literal global weighted identity")
        need(weighted_sum < total_weight and best <= 0, "strict average failed")
        bests.append(best)
    return dict(scenarios=len(candidates), expanded_template_instances=sum(len(autos)*s*len(instance["templates"])
                 for _ in candidates), largest_best_deficit=max(bests),
                all_invisible_cross_site_edges_added=True)


def singleton(cert):
    name = cert["shape"]
    n = max(v for e in SHAPES[name] for v in e)+1
    s = 7-n
    g,parents = cert["site"],cert["parents"]
    live = sorted({v for v in range(5) if any(p>>v&1 for p in parents)
                   or any(g>>k&1 and v in e for k,e in enumerate(PAIRS))})
    pos = {v:6+i for i,v in enumerate(live)}
    graph = set(combinations(range(6),2)) - {(s-1+a,s-1+b) for a,b in SHAPES[name]}
    graph |= {(s-1+b,pos[p]) for b,mask in enumerate(parents) for p in live if mask>>p&1}
    graph |= {edge(pos[a],pos[b]) for k,(a,b) in enumerate(PAIRS) if g>>k&1}
    order = 6+len(live)
    need(order == cert["order"], "singleton order")
    bits = [int((a,b) in graph) for b in range(1,order) for a in range(b)]
    bits += [0]*(-len(bits)%6)
    code = chr(order+63)+"".join(chr(63+sum(bits[i+j]<<(5-j) for j in range(6)))
                                 for i in range(0,len(bits),6))
    need(code == cert["graph6"], "singleton graph identity")
    cone = {(v,order) for v in range(order)}
    internal = [tuple(t) for t in cert["triangles"]]
    m = [tuple(e) for e in cert["matching"]]
    need(len({v for e in m for v in e}) == 2*len(m), "singleton nonmatching")
    packing = internal+[(a,b,order) for a,b in m]
    selected = set(m)|{(v,order) for v in cert["cover"]}
    for t in internal:
        selected |= boundary(t)
    value = literal_certificate(graph|cone,cone,packing,selected)
    need(packing and value <= 0 and value == -cert["credit_slack"], "singleton budget")
    return (name,g,*parents), bool(internal)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    started = time.monotonic()
    spec = importlib.util.spec_from_file_location("independent_contact_domain",SITES/"check.py")
    domains = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(domains)
    mixtures = json.loads((PACKAGE/"mixtures.json").read_text())
    need({row["shape"] for row in mixtures} == set(SHAPES) and len(mixtures) == 3,
         "mixture shape coverage")
    required = json.loads((SITES/"required-singletons.json").read_text())
    certs = json.loads((SITES/"singleton-certificates.json").read_text())
    certificates = {singleton(cert)[0]: singleton(cert)[1] for cert in certs}
    need(len(certificates) == len(certs) == 54 and sum(certificates.values()) == 1,
         "literal singleton coverage")
    report = {"verdict":"pass","families":[],"direct_singleton_certificates":54,
              "formal_verification":"none; no Lean or Rocq proof",
              "independent_scope":"Q-first local positive recipes; weighted arithmetic and ambient joins",
              "domain_prerequisite":"separate review-sites contact-first census, regenerated here",
              "read_only_default":True}
    with tempfile.TemporaryDirectory(prefix="three-missing-transfer-") as temp:
        binary = Path(temp)/"pricing"
        subprocess.run(["c++","-std=c++20","-O3",str(HERE/"pricing.cpp"),"-o",str(binary)],check=True)
        for instance in mixtures:
            name = instance["shape"]
            data = coefficients(instance)
            n,s,core,marked,autos,D,base,terms = data
            domain,domain_stats = domains.column_domain(name)
            rows,stats = run_prices(binary,n,base,terms,domain)
            expected_count,expected_D,expected_max,expected_exceptions = EXPECTED[name]
            need(len(domain) == expected_count and D == expected_D, "domain or denominator")
            failures = {tuple(site) for site,row in zip(domain,rows) if row[0] >= D}
            need(failures == set(map(tuple,required[name])) and len(failures) == expected_exceptions,
                 "exception identification")
            need(all((name,*site) in certificates for site in failures), "unverified singleton exception")
            good = [(site,row[0]) for site,row in zip(domain,rows) if row[0] < D]
            max_N = max(value for site,value in good)
            need(max_N == expected_max and max_N < D, "strict weighted budget")
            # Stress high-price sites, empty and dense private graphs, and
            # multi-parent contacts, independently of producer witness rows.
            chosen = []
            for site,value in sorted(good,key=lambda p:(-p[1],p[0]))[:4]:
                chosen.append(site)
            for criterion in (lambda z:z[0]==0, lambda z:z[0].bit_count()>=6,
                              lambda z:sum(p.bit_count()>1 for p in z[1:])>=2):
                for site,value in good:
                    if criterion(site) and site not in chosen:
                        chosen.append(site)
                        break
            chosen = list(dict.fromkeys(chosen))
            probes,probe_stats = run_prices(binary,n,base,terms,chosen,True)
            recipe_maps = [decode_recipe(row,terms) for row in probes]
            ambient = ambient_probes(instance,data,chosen,recipe_maps)
            report["families"].append(dict(shape=name,site_types=len(domain),
                tip_automorphisms=len(autos),centers=s,templates=len(instance["templates"]),
                denominator=D,core_numerator=base,boundary_terms=len(terms),
                maximum_retained_numerator=max_N,exceptional_singletons=len(failures),
                direct_local_recipes=stats[0],full_recipes=stats[1],partial_recipes=stats[2],
                multi_parent_obligations_checked=stats[3],domain=domain_stats,
                ambient_probes=ambient))
    report["total_site_types"] = sum(f["site_types"] for f in report["families"])
    report["retained_site_types"] = report["total_site_types"]-54
    report["direct_local_recipes"] = sum(f["direct_local_recipes"] for f in report["families"])
    files = [HERE/"check.py",HERE/"pricing.cpp",PACKAGE/"mixtures.json",SITES/"check.py",
             SITES/"required-singletons.json",SITES/"singleton-certificates.json"]
    report["input_sha256"] = {str(p.relative_to(PACKAGE)) if p.is_relative_to(PACKAGE) else p.name:
                              sha256(p.read_bytes()).hexdigest() for p in files}
    report["elapsed_seconds"] = round(time.monotonic()-started,3)
    output = json.dumps(report,indent=2)+"\n"
    if args.output:
        args.output.write_text(output)
    print(output,end="")


if __name__ == "__main__":
    main()
