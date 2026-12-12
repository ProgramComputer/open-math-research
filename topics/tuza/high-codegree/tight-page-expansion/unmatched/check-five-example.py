from collections import Counter
from itertools import combinations
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent

from verify import load_weights,visible_signature
def main():
 q=json.loads((HERE/'five-tight-structural-example.json').read_text())
 E=set(map(tuple,q['edges']));n=q['vertices'];v=q['observer']
 N=[{(b if a==i else a) for a,b in E if i in (a,b)} for i in range(n)]
 assert n==25 and len(E)==97 and max(map(len,N))==11
 T=set()
 for a,b in E:
  common=N[a]&N[b];rim=[e for e in combinations(sorted(common),2) if e in E]
  assert 2<=len(common)<=5 and len(rim)<=6
  if len(rim)==6:
   T.add((a,b));small={i for i in common if len(common&N[i])==3};large=common-small
   assert len(small)==2 and len(large)==3 and all(tuple(sorted((x,y))) in E for x in small for y in large)
 assert sorted(T)==sorted(map(tuple,q['expected_tight'])) and len({a for e in T for a in e})==10
 assert all(a in N[v] and len(N[a])==11 for e in T for a in e)
 weights=load_weights(HERE.parent/'review/signatures.json',HERE.parent/'review/exact.json')
 old=sorted(N[v]);assert old==list(range(10));g=[sum(1<<i for i in old if i in N[x]) for x in old]
 w=[weights[visible_signature(g,*e)] for e in sorted(T)];assert w==q['weights']==[10]*5
 print('25 vertices, 97 edges, five visible tight edges, total incoming weight 50/36')
if __name__=='__main__':main()
