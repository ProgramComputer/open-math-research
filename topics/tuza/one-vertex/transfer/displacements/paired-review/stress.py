"""Challenge the supplied constructors by relabeling. Check their outputs separately."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from pathlib import Path
from random import Random
import string
import sys

import audit
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
import paired
import witnesses

assert __debug__

def relabel(case, seed):
    mapping = {}
    for pool in (string.ascii_lowercase.replace("x",""),string.ascii_uppercase):
        mapped = list(pool)
        if seed:
            Random(seed).shuffle(mapped)
        mapping.update(zip(pool, mapped))
    tr = str.maketrans(mapping)
    return tuple(row.translate(tr) for row in case), lambda word: "".join(sorted(word.translate(tr)))

def cost(ts):
    if not ts:
        return 0
    edges = sorted(set().union(*ts.values()))
    for n in range(1,1+len(edges)):
        if any(all(set(es)&t for t in ts.values()) for es in combinations(edges,n)):
            return n
    raise AssertionError

def assess(name, fixture, runner, seed):
    case, marker = relabel(fixture, seed)
    f,m,x,h,ends,bases,mates = audit.parse(case)
    q = len(bases)
    tris = audit.triangles(f|x)
    seen = []
    def normalize(items):
        return {"".join(e) for e in items}

    def inspect(frame, event, value):
        if (event!="return" or value is None or frame.f_code.co_name!="run"
                or frame.f_code.co_filename!=runner.__file__):
            return
        v = frame.f_locals
        s,b,pack,res = (normalize(v[key]) for key in ("sm","bm","compare","residual"))
        assert res <= bases.keys()
        for cover in (s,b):
            assert cover<=f|x and all(t&cover for t in tris.values())
        assert pack<=tris.keys()
        all_sides = [edge for tri in pack for edge in tris[tri]]
        assert len(all_sides)==len(set(all_sides)) and set(all_sides)<=f
        head = audit.triangles(res)
        hp, hc = audit.rank(head), cost(head)
        assert len(s)+len(b) <= 4*q + hc-2*hp
        assert len(pack)==q-v["D"]+v["g"]+v["m"]+hp <= q
        assert sum(t in head for t in pack)==hp
        assert normalize(v["sponsors"].values())<=pack
        assert not (normalize(v["sponsors"]) & pack)
        assert normalize(link[2] for link in v["paths"].values())<=pack
        if name=="limited":
            assert marker("aT") in normalize(v["req"]) and marker("bPR") in pack
            assert tris[marker("cTV")] & normalize(v["external"])
        if name=="mix-head":
            assert set(head)=={marker("abc"),marker("abd")} and hp==hc==1
            assert marker("aGH") in pack and marker("vL") in s
            assert marker("am") in res and marker("an") in res and marker("aK") in s
        if name=="mix-special":
            assert marker("a") in v["special"] and marker("c") not in v["special"]
            assert marker("bc") in res and marker("ab") not in res
            assert marker("bT") in s and marker("TO") in s
            assert marker("aUC") in pack and marker("aAB") in pack
        if name in {"mix-unexposed","mix-exposed","mix-idle"}:
            assert marker("aBD") in pack and marker("bT") in s and marker("aL") in s
        seen.append((len(s),len(b),len(pack),len(head)))

    with redirect_stdout(StringIO()):
        saved=sys.getprofile()
        sys.setprofile(inspect)
        try:
            runner.check(name,case[:3],case[3],tries=12)
        finally:
            sys.setprofile(saved)
    assert len(seen)==12
    return seen

if __name__=="__main__":
    total=0
    for name,fixture in (audit.paired | audit.joint | audit.mix | {"limited":audit.limited}).items():
        outcomes = []
        for runner in ([paired,witnesses] if name in audit.paired else [witnesses]):
            for seed in (0,27,53):
                outcomes += assess(name, fixture, runner, seed)
        total+=len(outcomes)
        print(f"{name:18} {len(outcomes):2}",sorted(set(outcomes)))
    print("total runs",total)
