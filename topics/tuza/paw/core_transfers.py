"""Exhaustive paw core packings/covers and side-profile domination."""
from itertools import combinations
W={(2,3),(2,4),(3,4),(2,5)}
EE=tuple(sorted({(0,1)}|{(i,j) for i in (0,1) for j in range(2,6)}|W))
EI={e:i for i,e in enumerate(EE)}
TS=tuple(t for t in combinations(range(6),3) if set(combinations(t,2))<=set(EE))
TM=tuple(sum(1<<EI[e] for e in combinations(t,2)) for t in TS)

def boundary(mask,z):return sum(1<<j for j in range(3) if mask>>EI[z,j+3]&1)

def core_table():
 states={0:()}
 for t,m in zip(TS,TM):
  for used,packing in tuple(states.items()):
   if not used&m:states[used|m]=packing+(t,)
 target=[m for t,m in zip(TS,TM) if set(t)&{0,1}]
 outside=sum(1<<i for i,e in enumerate(EE) if not set(e)&{0,1})
 best={}
 for cover in range(1<<len(EE)):
  if not all(cover&m for m in target):continue
  for used,packing in states.items():
   if used&outside&~cover:continue
   a=8*boundary(used,0)+boundary(cover,0);b=8*boundary(used,1)+boundary(cover,1)
   cost=cover.bit_count()-2*len(packing)
   if (a,b) not in best or cost<best[a,b]['cost']:
    best[a,b]={'cost':cost,'packing':packing,'cover':[e for i,e in enumerate(EE) if cover>>i&1]}
 return best,len(states)
def frontier(rows,indices,fields):
 maximal=[]
 vectors={i:sum((rows[i][f] for f in fields),[]) for i in indices}
 for i in indices:
  p=vectors[i]
  if any(all(a<=b for a,b in zip(p,vectors[j])) for j in maximal):continue
  maximal=[j for j in maximal if not all(a<=b for a,b in zip(vectors[j],p))]
  maximal.append(i)
 return maximal

def contact_table():
 forced=1<<EI[3,4];states={0:()}
 for t,m in zip(TS,TM):
  if m&forced:continue
  for used,packing in tuple(states.items()):
   if not used&m:states[used|m]=packing+(t,)
 target=[m for t,m in zip(TS,TM) if set(t)&{0,1}]
 outside=sum(1<<i for i,e in enumerate(EE) if not set(e)&{0,1});best={}
 for cover in range(1<<len(EE)):
  if not cover&forced or not all(cover&m for m in target):continue
  for used,packing in states.items():
   if used&outside&~cover:continue
   a=8*boundary(used,0)+boundary(cover,0);b=8*boundary(used,1)+boundary(cover,1)
   value=cover.bit_count()-2*len(packing)
   if (a,b) not in best or value<best[a,b]['cost']:
    best[a,b]={'cost':value,'packing':packing,'cover':[e for i,e in enumerate(EE) if cover>>i&1]}
 return best
