"""The extra idle-owner restriction prevents a request on a designated leg."""
from audit import bad, parse, triangles, side, pairs, rank
assert __debug__
f,m,x,heads,ends,bases,owners = parse(bad)
assert [rank(triangles(g)) for g in (f,f-m,(f-m)|x)]==[9,9,9]
Ts = triangles(f)
contacts = {t for t in Ts if len(set(t)&heads)==1}
ordinary = {t for t in contacts if t[:2] not in m}
assert all(set(t[:2])<=ends for t in ordinary)
active = {e for t in ordinary for e in Ts[t] if e[1] in heads}
hard = {t for t in contacts-ordinary if not Ts[t]&active}
owners_of = {e:pairs(a+b+r)-{a+b} for (a,b),r in bases.items() for e in (r+a,r+b)}
covered = set(bases) | {t[:2] for t in contacts}
assert len(covered)==17 and all(covered & s for s in triangles(f|x).values())

def name(t):
    return "".join(sorted(t))

# Run the designation rule without test 3's restriction on hard contacts.
used = set()
blocked = set()
designated_legs = set()
assigned = set()
requests = set()
for choice, expected in [("kQV",{"Tc"}), ("aTU",{"Tc"}), ("hPW",{"Tc","Ta"})]:
    t = name(choice)
    assert t in hard and t[:2] not in used and not requests&Ts[t]
    for e in Ts[t]-{t[:2]}:
        legs = owners_of[e]
        assert legs&(active|requests)
        blocked |= legs
        designated_legs.add(e)
    used.add(t[:2])
    assigned |= {u for u in ordinary if Ts[u]&blocked}
    assert len({z[:2] for z in assigned})==len(assigned)
    for u in assigned:
        r,s,a = u
        for p,q in [(r,s),(s,r)]:
            b,h = owners[a,p],owners[a,q]
            for z in ends-{p}:
                if name(a+b+z) in Ts and owners.get((b,z))!=h:
                    requests.add(z+a)
    assert requests==expected
    print(choice, "requests",sorted(requests),"requested designated legs",sorted(requests&designated_legs))
assert requests&designated_legs=={"Ta"}
print("direct cover",len(covered))
