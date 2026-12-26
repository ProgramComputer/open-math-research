from itertools import combinations
from collections import Counter
from functools import lru_cache

def partitions(n):
    if n == 0:
        yield ()
    else:
        for p in partitions(n-1):
            for j in range(max(p, default=-1)+2):
                yield p+(j,)

def edges(t):
    return frozenset(frozenset(e) for e in combinations(t, 2))

def build(pattern):
    nh = 2 + 3*pattern.count('P') + pattern.count('E')
    for h in partitions(nh):
        if h[0] == h[1]:
            continue
        for r in partitions(1 + pattern.count('E')):
            if 0 in r[1:]:
                continue
            H = iter(chr(97+j) for j in h[2:])
            R = iter(chr(82+j) for j in r[1:])
            packed = ['abR']
            extra, contacts, labels = set(), [], []
            for u, mode in zip('aab', pattern):
                if mode == 'E':
                    y, s = next(H), next(R)
                    packed.append(u+y+s)
                    extra.add('R'+s)
                    contacts.append(u+s)
                    labels.append((y,s))
                else:
                    d,c,f = next(H),next(H),next(H)
                    packed.extend([u+d+f,d+c+'R'])
                    contacts.append(u+d)
                    labels.append((d,c,f))
            if len(set(contacts)) != 3:
                continue
            M = frozenset(frozenset(t) for t in packed)
            if any(len(t) != 3 for t in M):
                continue
            if len(set().union(*(edges(t) for t in M))) != 3*len(M):
                continue
            yield (M, frozenset(frozenset(e) for e in extra), tuple(contacts)), labels

def maxgain(M,F):
    H = {u for t in M for u in t if u.islower()}
    G = F.union(*(edges(t) for t in M), (frozenset((u,'x')) for u in H))
    T = [edges(t) for t in combinations(set().union(*G),3) if edges(t)<=G]
    @lru_cache(None)
    def go(left, k):
        if not k:
            return True
        if len(left)<3*k:
            return False
        live = [t for t in T if t <= left]
        if len(live)<k:
            return False
        num = Counter(e for t in live for e in t)
        e = min(num, key=num.get)
        return any(go(left-t,k-1) for t in live if e in t) or go(left-{e},k)
    return go(G,len(M)+1)

def claim(pattern,M,L):
    has=lambda t: frozenset(t) in M
    if pattern.startswith('EE'):
        return pattern[2]=='P' and has('b'+L[0][0]+L[1][0])
    if pattern.startswith('PP'):
        return has('a'+L[0][0]+L[1][0])
    _,s = L[0]
    d,c,f=L[1]
    if pattern[2]=='E':
        return L[2][1]==s and (has('b'+d+s) or (has('a'+c+s) and has('b'+f+s)))
    return L[2][0]==c and has('a'+c+s) and has('b'+c+f)

import check
for p in ('EEE','EEP','EPE','EPP','PPE','PPP'):
    ours={}
    for key,L in build(p):
        M,F,_ = key
        assert key not in ours
        ours[key] = maxgain(M,F)
        if not ours[key]:
            assert claim(p,M,L)
    theirs={(frozenset(map(frozenset,M)),frozenset(map(frozenset,F)),C):
            check.augment(M,F) for M,F,C in check.profiles(p)}
    assert ours==theirs
    print(p, len(ours), sum(ours.values()), len(ours)-sum(ours.values()))
