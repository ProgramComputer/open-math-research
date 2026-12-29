"""Why omitting the pairing safeguard can break the stated procedure."""
from fixtures import add, boundary, parse, rank, triangles
from enumerate_orders import word

assert __debug__

for data in (boundary,add(boundary,("","","TZ",""))):
    f,m,x,h,ends,native,owner=parse(data)
    ranks=[rank(triangles(g)) for g in (f,f-m,(f-m)|x)]
    assert ranks==[9,9,9]
    ts=triangles(f)
    contacts={t for t in ts if len(set(t)&h)==1}
    ordinary={word(t) for t in ("aRS","aRP","cDE","fWX")}
    hard={word(t) for t in ("bRD","kPE","hSW")}
    assert contacts==ordinary|hard
    assert all(set(t[:2])<=ends and t[:2] not in m for t in ordinary)
    assert all(t[:2] in m for t in hard)
    active={e for t in ordinary for e in ts[t] if e[1] in h}
    assert all(not active&ts[t] for t in hard)
    assert all(sum(r+i in active for i in n)<=1 for n,r in native.items())
    assert {t for t in ts if len(set(t)&h)==2}-{word(n+r) for n,r in native.items()}=={"Tab","Tah","Tbc"}
    assert all(t[0]!="T" and t[1]!="T" for t in ordinary)
    # The only clean alternatives are abT via aRP and cbT via cDE.
    assert owner['b','T']=='h' and owner['a','T']=='c'
    assert owner['a','P']==owner['c','E']=='k'
    assert owner['a','S']=='h' and owner['a','R']=='b'
    blocked={word(a+owner[a,p]) for r,s,a in hard for p in (r,s)}
    assert blocked=={"ab","ah","ak","bc","ck","fh"}
    assert all(any(r+a in active for a in n) for n,r in native.items() if n in blocked)
    # All hard contacts can be designated. The only live rows are a and c.
    omitted={"ab","ah","ak","bc","ck"}
    assert not triangles(omitted)
    direct=(native.keys()-omitted)|{t[:2] for t in hard}|{"Xf","Tb","ax","cx"}
    direct|={"Ra","Sa","Pa","Dc","Ec"}
    assert direct<=f|x and len(direct)==16
    misses={t for t,e in triangles(f|x).items() if not e&direct}
    assert misses=={"Tah"}
    repaired=direct|{"ah"}
    assert all(e&repaired for e in triangles(f|x).values())
    print("exposed", "T" in ends, "ranks", *ranks, "miss", *misses, "repaired",len(repaired))
