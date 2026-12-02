"""Matching-first independent reconstruction of frontier profiles."""
import exact_graph_checks as r

def side_profile(row,removed=(),fixed_cost=0):
 n=row['n'];ee=r.g6_edges(row['graph6'],n)|frozenset((a,n+b) for a,b in row['contacts'])
 ee=ee-frozenset(removed);ee,vc=r.covers(ee,set(range(n)));idx={e:i for i,e in enumerate(ee)}
 full=(1<<len(ee))-1;best=[99]*64;witness=[None]*64
 for mm in r.matchings(n+3,ee):
  tips=sum(1<<j for j in range(3) if any(n+j in e for e in mm))
  m_mask=sum(1<<idx[e] for e in mm)
  for covered in range(8):
   c_mask=sum(1<<i for i,e in enumerate(ee) if any(covered>>j&1 and n+j in e for j in range(3)))
   qq=vc(full&~m_mask&~c_mask)
   if qq is None:continue
   value=fixed_cost+len(qq)-len(mm)
   for spent in range(8):
    if not spent&tips:
     i=8*spent+covered
     if value<best[i]:best[i],witness[i]=value,{'M':mm,'Q':qq,'removed':list(removed),'fixed_cost':fixed_cost}
 return best,witness
