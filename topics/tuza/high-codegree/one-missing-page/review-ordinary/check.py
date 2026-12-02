"""Read-only ordinary-site census and positive certificate checker.

Default: python3 check.py
Optional fresh matching-first reconstruction: python3 check.py --rediscover
Only --output requests a persistent write. Rediscovery builds in a temporary
directory. All data dependencies are included beside this file.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
PAIRS = tuple(combinations(range(6), 2))


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def graph6(n, edges):
    bits = [int((a,b) in edges) for b in range(1,n) for a in range(b)]
    bits += [0] * (-len(bits) % 6)
    return chr(63+n) + "".join(chr(63+sum(bits[k+j]<<(5-j) for j in range(6)))
                              for k in range(0,len(bits),6))


def make_link(mask):
    outside = {e for j,e in enumerate(PAIRS) if mask>>j&1}
    degrees = [sum(v in e for e in outside) for v in range(6)]
    require(all(1 <= d <= 4 for d in degrees[:5]) and degrees[5] != 1,
            "inadmissible site mask")
    n = 11 if degrees[5] else 10
    edges = set(combinations(range(5),2)) | {(a,a+5) for a in range(5)}
    edges |= {(a+5,b+5) for a,b in outside}
    require(all(2 <= sum(v in e for e in edges) <= 5 for v in range(n)),
            "link degree constraint")
    return n, edges


def census():
    generators = []
    for a in range(4):
        p = list(range(6))
        p[a],p[a+1] = p[a+1],p[a]
        generators.append([PAIRS.index(tuple(sorted((p[x],p[y])))) for x,y in PAIRS])
    seen, result, sizes = set(), {}, Counter()
    labelled = 0
    for mask in range(1<<15):
        if mask in seen:
            continue
        orbit, queue = {mask}, [mask]
        for current in queue:
            for mapping in generators:
                image = sum(1<<mapping[j] for j in range(15) if current>>j&1)
                if image not in orbit:
                    orbit.add(image)
                    queue.append(image)
        seen.update(orbit)
        outside = [e for j,e in enumerate(PAIRS) if mask>>j&1]
        degrees = [sum(v in e for e in outside) for v in range(6)]
        if any(not 1 <= d <= 4 for d in degrees[:5]) or degrees[5] == 1:
            continue
        require(mask == min(orbit), "orbit representative")
        n, edges = make_link(mask)
        result[mask] = dict(order=n, graph6=graph6(n,edges))
        labelled += len(orbit)
        sizes[len(orbit)] += 1
    require(len(seen)==1<<15, "universe coverage")
    require(len(result)==305 and labelled==19941, "census count")
    return result,labelled,dict(sorted(sizes.items()))


def verify_identity(row, domain):
    ident = row["type"]
    require(type(ident) is int and ident in domain, "unknown type identifier")
    require(row["order"] == domain[ident]["order"] and
            row["graph6"] == domain[ident]["graph6"], "type encoding differs")
    return ident


def check_witness(row, domain):
    ident = verify_identity(row,domain)
    n, link = make_link(ident)
    triangles = [tuple(t) for t in row["triangles"]]
    matching = [tuple(e) for e in row["matching"]]
    cover = row["cover"]
    require(len(cover)==len(set(cover)) and all(type(v) is int and 0<=v<n for v in cover),
            "bad link cover")
    ends = [v for e in matching for v in e]
    require(len(ends)==len(set(ends)), "not a matching")
    require(all(len(e)==2 and e[0]<e[1] and e in link for e in matching),
            "bad matching edge")
    # Reconstruct the actual ambient packing and selected edges. The ambient
    # center is n; link vertices retain labels 0..n-1.
    graph = link | {(v,n) for v in range(n)}
    packing = triangles + [(a,b,n) for a,b in matching]
    selected = set(matching) | {(v,n) for v in cover}
    for t in triangles:
        require(len(t)==3 and tuple(sorted(set(t)))==t, "bad packed triangle")
        selected |= set(combinations(t,2))
    used = set()
    for t in packing:
        boundary = set(combinations(t,2))
        require(boundary <= graph and not boundary & used, "invalid ambient packing")
        used |= boundary
    require(selected <= graph, "selected nonedge")
    require(all({(a,b),(a,n),(b,n)} & selected for a,b in link),
            "uncovered triangle at center")
    require({e for e in used if max(e)<n} <= selected,
            "packed edge outside center not deleted")
    require(len(selected)<=2*len(packing), "ambient budget failure")
    require(packing, "empty removal certificate")
    return ident, bool(triangles), 2*len(packing)-len(selected)


def decompose(edges):
    if not edges:
        return []
    a,b = min(edges)
    for c in sorted({v for e in edges for v in e}):
        t = tuple(sorted((a,b,c)))
        if len(set(t)) != 3:
            continue
        boundary = set(combinations(t,2))
        if boundary <= edges:
            rest = decompose(edges-boundary)
            if rest is not None:
                return [t]+rest
    return None


def rediscover(domain, removed):
    records = {d["graph6"]:i for i,d in domain.items()}
    with tempfile.TemporaryDirectory(prefix="ordinary-singletons-") as folder:
        exe = Path(folder)/"singletons"
        subprocess.run(["c++","-std=c++17","-O3",str(ROOT/"reconstruct-singletons.cpp"),
                        "-o",str(exe)],check=True)
        output = subprocess.check_output([str(exe)],input="\n".join(records)+"\n",text=True)
    seen, positive = set(),set()
    for line in output.splitlines():
        code,mode,*words = line.split()
        require(code in records and code not in seen, "rediscovery identity")
        seen.add(code)
        if mode=="P":
            require(not words, "unexpected retained witness")
            continue
        require(mode=="S" and len(words)==3, "rediscovery output")
        ident = records[code]
        n, link = make_link(ident)
        ee = [(a,b) for b in range(1,n) for a in range(b) if (a,b) in link]
        r,m,q = map(int,words)
        require(0<=r<1<<len(ee) and 0<=m<1<<len(ee) and 0<=q<1<<n,
                "rediscovery mask range")
        triangles = decompose({e for j,e in enumerate(ee) if r>>j&1})
        require(triangles is not None, "bad rediscovery triangle packing")
        row = dict(type=ident,**domain[ident],triangles=triangles,
                   matching=[e for j,e in enumerate(ee) if m>>j&1],
                   cover=[v for v in range(n) if q>>v&1])
        check_witness(row,domain)
        positive.add(ident)
    require(seen==set(records) and positive==removed, "rediscovery outcomes differ")
    return len(positive)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rediscover",action="store_true")
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    started = time.monotonic()
    domain,labelled,orbits = census()
    positive = json.loads((ROOT/"positive-witnesses.json").read_text())
    retained = json.loads((ROOT/"retained-types.json").read_text())
    identifiers = json.loads((ROOT/"type-identifiers.json").read_text())
    removed,kept = set(),set()
    outcomes,slacks = Counter(),Counter()
    for row in positive:
        ident,augmented,slack = check_witness(row,domain)
        require(ident not in removed,"duplicate removal")
        removed.add(ident)
        outcomes["augmented" if augmented else "ordinary"] += 1
        slacks[slack] += 1
    for row in retained:
        ident = verify_identity(row,domain)
        require(ident not in kept,"duplicate retained type")
        kept.add(ident)
    require(not removed & kept and removed|kept==set(domain),"classification coverage")
    require(len(removed)==183 and len(kept)==122,"classification counts")
    seen = set()
    for row in identifiers:
        ident = verify_identity(row,domain)
        require(ident not in seen,"duplicate exported identifier")
        require(row["outcome"]==("removed" if ident in removed else "retained"),
                "wrong exported outcome")
        seen.add(ident)
    require(seen==set(domain),"identifier export coverage")
    require((ROOT/"retained-links.g6").read_text().splitlines()==[r["graph6"] for r in retained],
            "retained graph6 export differs")
    result = dict(verdict="pass",ordinary_types=len(domain),admissible_labelled_patterns=labelled,
                  orbit_size_histogram=orbits,positive_removal_certificates=len(removed),
                  removal_types=dict(outcomes),credit_slack_histogram=dict(sorted(slacks.items())),
                  retained_types=len(kept),retained_order_histogram=dict(Counter(domain[i]["order"] for i in kept)),
                  identifier_export_types=len(seen),read_only_default=True,
                  formal_verification="none; no Lean/Rocq proof")
    if args.rediscover:
        result["independently_rediscovered_removals"] = rediscover(domain,removed)
    result["file_sha256"] = {name:sha256((ROOT/name).read_bytes()).hexdigest() for name in
                             ("check.py","reconstruct-singletons.cpp","positive-witnesses.json",
                              "retained-types.json","retained-links.g6","type-identifiers.json")}
    result["elapsed_seconds"] = round(time.monotonic()-started,3)
    text = json.dumps(result,indent=2)+"\n"
    if args.output:
        args.output.write_text(text)
    print(text,end="")


if __name__=="__main__":
    main()
