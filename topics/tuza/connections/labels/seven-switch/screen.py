from itertools import combinations,product,permutations
from functools import lru_cache
from collections import Counter
def pair(a,b):return tuple(sorted([a,b]))
def analyze(m):
 O=[tuple(i for i,x in enumerate(m) if x>>j&1) for j in range(7)]
 edge={e:(j,next(v for v in t if v not in e)) for j,t in enumerate(O) for e in combinations(t,2)}
 D=[d for d in combinations(sorted(edge),3) if len(set(sum(d,())))==3 and len({edge[e][0] for e in d})==3]
 paths=[list(combinations(t,2)) for t in O]
 kill={e:sum(1<<i for i,d in enumerate(D) if e in d) for e in edge}
 @lru_cache(None)
 def cost(w):
  if not w:return 0
  return 1+min(cost(w&~kill[e]) for e in D[(w&-w).bit_length()-1])
 full=(1<<len(D))-1
 def bits(p):
  w=full
  for e in p:w &= ~kill[e]
  return w
 bad={p:cost(bits(p)) for p in product(*paths) if cost(bits(p))>=4}
 # For a fixed bad prescription, can every change to a labeled position fail?
 # Two distinct safe changes on one triple imply a legal change when pair constraints are absent.
 fixed=[]
 for p in bad:
  safe=set()
  for i in range(7):
   for e in paths[i]:
    if p[:i]+(e,)+p[i+1:] not in bad:safe.add(e)
  for k in range(8):
   if any(all(len({e for e in d if e in safe and edge[e][0] not in S})<2 for d in D)
          for S in combinations(range(7),k)):
    fixed.append(k);break
 return max(bad.values()),len(bad),min(fixed)
if __name__=='__main__':
 for t,line in enumerate(open('reps.txt')):
  print(t,*analyze(list(map(int,line.split()))))
