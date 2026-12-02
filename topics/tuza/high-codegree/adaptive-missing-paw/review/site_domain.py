"""Reconstruct the paw site domain and verify all retained positive singleton hints."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json

from geometry import column_domain, full_link, require, shape_data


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
    n,link,ordered,code=full_link("paw",site,parents)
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

def replay(hints_path):
    domain, census = column_domain("paw")
    require(len(domain) == 99_476, "paw domain count")
    domain_bytes = "".join(" ".join(map(str, row)) + "\n" for row in domain).encode()
    domain_hash = sha256(domain_bytes).hexdigest()
    record = json.loads(hints_path.read_text())
    require(record["version"] == 1 and record["domain_sha256"] == domain_hash,
            "singleton hints must index the regenerated paw domain")
    _, _, _, capacities, autos, tip_images = shape_data("paw")
    require(capacities == (3, 2, 2, 1) and len(autos) == 2, "paw boundary geometry")
    selected = set()
    modes, slacks = Counter(), Counter()
    for ident, triangles, matching, cover in record["hints"]:
        require(0 <= ident < len(domain) and ident not in selected, "invalid singleton index")
        site, *parents = domain[ident]
        certificate = check_certificate(site, parents, triangles, matching, cover)
        selected.add(ident)
        modes["augmented" if triangles else "ordinary"] += 1
        slacks[certificate["credit_slack"]] += 1
    require(len(selected) == 61_722, "singleton certificate count")
    retained = [row for ident, row in enumerate(domain) if ident not in selected]
    require(len(retained) == 37_754, "retained site count")
    return retained, {
        "census": census,
        "domain_sha256": domain_hash,
        "positive_singletons": len(selected),
        "singleton_modes": dict(sorted(modes.items())),
        "singleton_slacks": dict(sorted(slacks.items())),
        "retained_sites": len(retained),
        "tip_boundary_permutations": len(tip_images),
    }
