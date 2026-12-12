"""Verify the literal cores and their two endpoint-link charges."""
import argparse
import json
import sys
from itertools import combinations, permutations, product
from pathlib import Path

def geometry(full):
    # Vertices 5 and above are exactly the exterior contacts on at least two clique vertices.
    contacts={5:(0,1,2),6:(0,3),7:(0,4),8:(1,3),9:(1,4),10:(2,3),11:(2,4)}
    if full:contacts[12]=(3,4)
    E=set(combinations(range(5),2))|{(c,v) for v,cs in contacts.items() for c in cs}
    T={t for t in combinations(range(max(contacts)+1),3) if set(combinations(t,2))<=E}
    ports=[[i for i,vs in contacts.items() if v in vs] for v in range(5)]
    return E,T,ports

def core(full,cert):
    E,triangles,ports=geometry(full)
    vals=[]
    for P,X in cert:
        purchase={tuple(e) for e in X}
        assert P and purchase<=E and len(X)==len(purchase)
        assert all(tuple(t) in triangles for t in P)
        packed={e for t in P for e in combinations(t,2)}
        assert len(packed)==3*len(P) and all(purchase.intersection(combinations(t,2)) for t in triangles)
        states=[]
        for c in range(5):
            ext=ports[c]
            states.append(tuple(sum(1<<j for j,v in enumerate(ext) if (c,v) in family)
                                for family in (packed,purchase)))
        vals.append((len(X)-2*len(P),states))
    return vals

def scatter(mask,p):
    return sum(1<<b for j,b in enumerate(p) if mask>>j&1)

def setup(stub):
    full=stub=='full'
    cert=json.loads((Path(__file__).parent/(stub+'-certificate.json')).read_text())
    rows=core(full,cert)
    charges=[d+sum((o&~f).bit_count() for o,f in s[:3]) for d,s in rows]
    cols=[]
    for c in [3,4]:
        width=4 if full else 3
        states=[s[c] for _,s in rows]
        cols.append(sorted({tuple(16*scatter(o,p)+scatter(f,p) for o,f in states)
                            for p in permutations(range(width))}))
    return charges,cols
def main():
    arg=argparse.ArgumentParser()
    arg.add_argument('shape',choices=['hole','full'])
    arg.add_argument('--columns',action='store_true')
    args=arg.parse_args()
    charges,fields=setup(args.shape)
    columns=sorted({i for role in fields for field in role for i in field})
    if args.columns:
        print(*columns)
        return
    vectors=[{},{}]
    orbit_count=0;label_count=0
    for line in sys.stdin:
        site,orbit,*cost=map(int,line.split())
        assert len(columns)==len(cost)
        orbit_count+=1;label_count+=orbit
        prices=dict(zip(columns,cost))
        for i,role in enumerate(fields):
            for field in role:
                v=tuple(prices[x] for x in field)
                vectors[i].setdefault(v,(site,field))
    assert orbit_count==({True:12636,False:13029}[args.shape=="full"])
    print(args.shape,orbit_count,"endpoint orbits,",label_count,"labelled encodings")
    def dominates(v,w):return all(a>=b for a,b in zip(v,w))
    maxima=[]
    for vec in vectors:
        assert vec
        M=[]
        for v in sorted(vec,reverse=True):
            if not any(dominates(w,v) for w in M):M.append(v)
        maxima.append(M)
    fail=0;worst=-999;gap=None
    for a,b in product(*maxima):
        cost=min(u+v+w for u,v,w in zip(charges,a,b))
        worst=max(worst,cost)
        if cost>0:
            fail+=1
            if gap is None:gap=(vectors[0][a],vectors[1][b],a,b)
    print(args.shape,'charges',charges,'vectors',[len(r) for r in vectors],
          'maximal',list(map(len,maxima)),'worst',worst,'failures',fail,'first',gap)
    if fail:raise SystemExit(1)
if __name__=='__main__':main()
