"""Relabel inputs and validate the packed checker outputs independently."""
from fixtures import old,provided,test,add,parse,rank,triangles
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from pathlib import Path
from random import Random
import string
import sys

import audit
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
import packed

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
        enlarged = normalize(v["enlarged"])
        assert res<=enlarged<=bases.keys()
        assert len(enlarged-res)==2*(len(v["obligation"])//2)
        head = audit.triangles(enlarged)
        hp, hc = audit.rank(head), cost(head)
        assert len(s)+len(b) <= 4*q + hc-2*hp
        assert len(pack)==q-v["D"]+v["g"]+v["m"]+hp <= q
        assert sum(t in head for t in pack)==hp
        assert normalize(v["sponsors"].values())<=pack
        assert not (normalize(v["sponsors"]) & pack)
        assert normalize(link[2] for link in v["paths"].values())<=pack
        if name.startswith("packed-switch"):
            assert marker("a") in v["special"] and marker("c") not in v["special"]
            assert marker("aUC") in pack and marker("aAB") in pack
            assert marker("bvT") in pack and len(v["waiting"])==1
            assert len(enlarged-res)==(2 if name=="packed-switch-c" else 0)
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
    mixed={}
    for leg in 'ac':
        src=audit.mix['mix-special']
        mixed["packed-switch-"+leg]=add(
            (src[0].replace("ayO",leg+"yO"),src[1],src[2],src[3].replace('bT','')),
            ('yrD bvT','OD','DE',''))
    src=audit.mix['mix-head']
    mixed["packed-unexposed"]=add((*src[:3],src[3].replace('vL','')),('vtL','','',''))
    for data in mixed.values():
        f,m,x,h,ends,base,_=parse(data)
        assert [rank(triangles(g)) for g in (f,f-m,(f-m)|x)]==[len(base)]*3
    cases=audit.paired | audit.joint | audit.mix | {"limited":audit.limited} | old | mixed
    cases.update({"packed-"+n:data for n,data in (provided|test).items()})
    for name,data in cases.items():
        outcomes = []
        for seed in (0,27,53):
            outcomes += assess(name, data, packed, seed)
        total+=len(outcomes)
        print(f"{name:20} {len(outcomes):2}",sorted(set(outcomes)))
    print(len(cases),"graphs,",total,"runs")
