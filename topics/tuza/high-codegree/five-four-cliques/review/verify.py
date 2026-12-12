"""Reconstruct one saturated rooting per endpoint pair and replay literal reductions."""
from collections import Counter,defaultdict
from itertools import combinations,permutations,product
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent
ANCHORS=((3,4,5,6,7,8),(3,4,5,6,9,10),(3,4,7,8,9,10))
E11=list(combinations(range(11),2));PAIRS=list(combinations(range(3),2))
def edge(u,v):return tuple(sorted((u,v)))
def graph(rows):
 e={(0,1)}|{(s,t) for s in (0,1) for t in range(2,7)}|{(a,b) for a in (2,3,4) for b in (5,6)}
 for u,(m,*f) in enumerate(rows):
  ofs=7+5*u
  for j,(a,b) in enumerate(combinations(range(5),2)):
   if m>>j&1:e.add((ofs+a,ofs+b))
  for t,mask in enumerate(f,2):
   for v in range(5):
    if mask>>v&1:e.add((t,ofs+v))
  e.update((u,v) for v in {q for ee in e for q in ee if ofs<=q<ofs+5})
 return e
def wing(E,vs,anc):
 def enc(p):return sum(1<<(6*j+h) for j,x in enumerate(p) for h,a in enumerate(anc) if edge(x,a) in E)|sum(1<<(18+k) for k,(a,b) in enumerate(PAIRS) if edge(p[a],p[b]) in E)
 return min(enc(p) for p in permutations(vs))
def rooted(E,z):
 ps=[tuple(v for v in range(7+5*c,12+5*c) if edge(v,z) in E) for c in (0,1)]
 if any(len(a)!=2 for a in ps):return
 best=None
 for x,y in ((0,1),(1,0)):
  for d,o,p,q in product(permutations((5,6)),permutations({2,3,4}-{z}),permutations(ps[x]),permutations(ps[y])):
   labs=(x,y,z,*d,*o,*p,*q);parts=[];wings=[]
   for c in range(2):
    h=7+2*c
    off=7+5*labs[c]
    arms=tuple(sum(1<<k for k,v in enumerate(labs[3:7]) if edge(v,labs[j]) in E) for j in (h,h+1))
    parts.append((arms,edge(labs[h],labs[h+1]) in E))
    wings.append(wing(E,set(range(off,off+5))-set(labs),[labs[a] for a in ANCHORS[c]]))
   key=(*parts,*wings)
   if best is None or key<best[0]:best=(key,labs,wings)
 return best[1:]
def allowed(mask):
 e={v for j,v in enumerate(E11) if mask>>j&1}
 n=[{b if a==v else a for a,b in e if v in (a,b)} for v in range(11)]
 for a,b in e:
  shared=n[a]&n[b]
  if len(shared)>5:return False
  faces=e&set(combinations(sorted(shared),2))
  if len(faces)>6:return False
  if len(faces)==6:
   if a<2 and (a,b)!=(0,1):return False
   deg=sorted(sum(s in p for p in faces) for s in shared)
   if deg!=[2,2,2,3,3]:return False
 return True

def require(test,message):
    if not test:raise ValueError(message)


def literal(mask,packing,selection):
    require(0<=selection and not (selection & ~mask),'nonedge selected')
    triangles=[]
    for a,b,c in combinations(range(11),3):
        if a>=3:continue
        sides=sum(1<<E11.index(e) for e in ((a,b),(a,c),(b,c)))
        if sides & ~mask:continue
        triangles.append(sides)
        require(sides & selection,'uncovered centered triangle')
    require(0<=packing<1<<len(triangles),'invalid packing mask')
    used=0
    for j,sides in enumerate(triangles):
        if packing>>j&1:
            require(not used&sides,'packing edge reused')
            used|=sides
    unpaid=used & ~selection
    require(all(a<3 for j,(a,b) in enumerate(E11) if (unpaid>>j)&1),'unselected packed rim')
    s=[]
    for center,anchors in enumerate(ANCHORS):
        edges=[E11.index((center,a)) for a in anchors]
        for group in (used,selection):
            s.append(sum(1<<j for j,t in enumerate(edges) if group>>t&1))
    return (*s,selection.bit_count()-2*packing.bit_count())


def verify(rows, residual, folder, cxx):
    import gzip,subprocess,tempfile
    require(len(rows)==100119,'unexpected original catalogue')
    live=set(residual)
    require(len(live)==len(residual)==186,'wrong input from preceding step')
    with gzip.open(folder/'literals.json.gz','rt') as f:records=json.load(f)
    witnesses={(i,z,c):p for i,z,c,p in records}
    require(len(records)==len(witnesses),'duplicate stratum')
    for_root=defaultdict(set)
    for i,z,c in witnesses:for_root[i].add(z)
    require(set(for_root)==live and all(len(zs)==1 for zs in for_root.values()),'one actual pivot per root required')
    inputs=[];found=set();occ=Counter();literal_count=0
    for i in sorted(live):
        graph_edges=graph(rows[i])
        for z in (2,3,4):
            if all(sum(edge(z,v) in graph_edges for v in range(7+5*c,12+5*c))==2 for c in (0,1)):
                occ[i]+=1
        z=next(iter(for_root[i]))
        require(z in (2,3,4),'wrong page part')
        result=rooted(graph_edges,z)
        require(result is not None,'unavailable saturated page')
        labels,(a,b)=result
        old=sum(1<<j for j,(u,v) in enumerate(E11) if edge(labels[u],labels[v]) in graph_edges)
        for cross in range(16):
            added=sum(1<<E11.index((7+j//2,9+j%2)) for j in range(4) if cross>>j&1)
            shape=old|added
            if not allowed(shape):continue
            loc=i,z,cross
            require(loc in witnesses,'admissible core omitted')
            bank=witnesses[loc]
            require(bank and len(set(map(tuple,bank)))==len(bank),'empty or duplicate core witness')
            profiles=[literal(shape,p,x) for p,x in bank]
            literal_count+=len(bank);found.add(loc)
            inputs.append(' '.join(map(str,(i,z,cross,shape,a,b,len(bank),*(v for s in profiles for v in s)))))
    require(set(witnesses)==found and len(occ)==186 and sum(occ.values())==544,'wrong geometry')
    print(len(live),'pairs,',sum(occ.values()),'saturated page incidences;',len(found),
          'admissible crosses on one selected page per pair;',literal_count,'checked literal cores',flush=True)
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'wings'
        subprocess.run([cxx,'-O3','-std=c++20',HERE/'replay.cpp','-o',exe],check=True)
        subprocess.run([exe],input='\n'.join(inputs)+'\n',text=True,check=True)


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--survivors',required=True,type=Path)
    p.add_argument('--remaining',required=True,type=Path,help='186 original indices from the separately checked preceding step')
    p.add_argument('--cxx',default='c++')
    p.add_argument('--data',type=Path,default=HERE)
    args=p.parse_args()
    verify(json.loads(args.survivors.read_text()),json.loads(args.remaining.read_text()),args.data,args.cxx)
