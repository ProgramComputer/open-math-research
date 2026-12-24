from itertools import combinations, combinations_with_replacement
from functools import lru_cache
def ckit(es):
    stars=[sum(1<<i for i,e in enumerate(es) if v in e) for v in range(9)]
    full=(1<<len(es))-1
    mats=[]
    @lru_cache(None)
    def cov(mask):
        if not mask:return 0
        i,j=es[mask.bit_length()-1]
        return 1+min(cov(mask&~stars[i]),cov(mask&~stars[j]))
    def enum(mask,M):
        mats.append(M)
        while mask:
            bit=mask&-mask
            mask ^= bit
            i,j=es[bit.bit_length()-1]
            enum(mask&~(stars[i]|stars[j]),M|bit)
    enum(full,0)
    margins=[cov(full^M)-M.bit_count() for M in mats]
    if min(margins)<=0:return
    print(es,'mats',len(mats),'min residual cover',min(cov(full^M) for M in mats),'deficit',min(margins))
    exc=[]
    for X in range(full):
        if not any(cov(X^M)<=M.bit_count() for M in mats if M & X==M):exc.append(X)
    print('failures of proper subgraphs',len(exc))
for e in [[(4,5),(6,7)],[(4,5),(5,6)]]:
    choices=[x for x in combinations(range(4,8),2) if x not in e]
    for nb in combinations_with_replacement(choices,4):
        es=[(i,8) for i in range(4)]+list(e)+[(i,x) for i,row in enumerate(nb) for x in row]
        if any(sum(x in edge for edge in es)!=3 for x in range(8)):continue
        ckit(es)
