"""Independent ordinary-contact profile test. No imports from the proposal."""
from functools import lru_cache
from itertools import combinations
from collections import Counter

def edgelist(tri):
    return {tuple(sorted(p)) for p in combinations(tri,2)}

def profiles(code):
    data=['abR']
    contacts=[]
    for kind,h,ext,aux in zip(code,'aab','STV',('cde','fgh','ijk')):
        f,g,l=aux
        if kind=='P':
            data.extend([h+f+l,f+g+'R'])
            contacts.append(h+f+'R')
        else:
            data.append(h+f+ext)
            contacts.append(h+'R'+ext)
    vertices=''.join(dict.fromkeys(''.join(data)))
    def go(m,n,ne):
        if len(m)==len(vertices):
            t=lambda x:tuple(sorted(m[v] for v in x))
            olds={t(p) for p in data}
            if len(set().union(*(edgelist(x) for x in olds)))!=3*len(olds):return
            if len(set(t(p) for p in contacts))!=3:return
            yield olds,m.copy()
            return
        letter=vertices[len(m)]
        occupied={m[v] for p in data+contacts if letter in p for v in p if v in m}
        nums=range(1,n+2) if letter.islower() else range(-1,-ne-2,-1)
        for x in nums:
            if x in occupied:continue
            m[letter]=x
            yield from go(m,max(n,x),max(ne,-x))
            del m[letter]
    yield from go({},0,0)

def gain(olds,m):
    eds=set().union(*(edgelist(x) for x in olds))
    eds |= {(0,v) if v>0 else tuple(sorted((m['R'],v))) for v in m.values() if v!=m['R']}
    vtx=set(m.values())|{0}
    choices=[edgelist(t) for t in combinations(vtx,3) if edgelist(t)<=eds]
    ids={e:1<<i for i,e in enumerate(eds)}
    tri=[sum(ids[e] for e in c) for c in choices]
    @lru_cache(None)
    def rec(bits,k):
        if not k:return True
        if bits.bit_count()<3*k:return False
        left=[t for t in tri if t&bits==t]
        if len(left)<k:return False
        # branch on one edge with high triangle multiplicity, or skip it.
        seen=Counter()
        for t in left:
            for b in ids.values():
                if b&t:seen[b]+=1
        if len(seen)<3*k:return False
        e=max(seen,key=seen.get)
        for t in left:
            if t&e and rec(bits^t,k-1):return True
        return rec(sum(seen.keys())^e,k)
    return rec(sum(ids.values()),len(olds)+1)

def rule(case,owners,m):
    def has(tri):
        return tuple(sorted(m[x] for x in tri)) in owners
    if case[:2]=='EE':
        assert case[-1]=='P' and has('bcf') and m['i'] in (m['c'],m['f'])
    elif case[:2]=='EP':
        if case[-1]=='E':
            assert m['V']==m['S'] and (has('bfS') or (has('agS') and has('bhS')))
        else:
            assert m['i']==m['g'] and has('agS') and has('bgh')
    else:
        assert has('acf')
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for case in ('EEE','EEP','EPE','EPP','PPE','PPP'):
        total=survive=0
        for owners,m in profiles(case):
            total+=1
            if not gain(owners,m):
                survive+=1
                rule(case,owners,m)
        print(case,total,survive)
