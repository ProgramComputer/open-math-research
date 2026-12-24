"""Find residues for the finite cyclic example. Optional. Python 3.10+."""
from random import Random

labels = range(16)
pairs = [(i,j) for i in labels for j in labels if (i^j).bit_count() in (1,4)]
def good(d,p):
    diff = set((d[i]-d[j]) % p for i,j in pairs)
    if len(diff)!=80: return False
    if any((u+v)%p in diff for u in diff for v in diff): return False
    if any((d[i]+2*d[j]-3*d[k])%p==0 for i in labels for j in labels for k in labels if i!=j): return False
    for a,b in ((1,2),(2,-3),(-3,1)):
        from_prev = {(a*u)%p for u in diff}
        if any((b*(x-y))%p in from_prev for x in d for y in d):return False
        if sum((a*(x-y))%p in from_prev for x in d for y in d)!=80:return False
    return True

if __name__=='__main__':
    rng=Random(343)
    for p in (8191,16381,32749,65521,131071):
        for i in range(3000):
            d = [0,1] + rng.sample(range(2,p), 14)
            if good(d,p):
                print(p,d)
                break
