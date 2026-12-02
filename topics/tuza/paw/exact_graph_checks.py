"""Exact graph checks, separately written during local-reduction review.

No imports from the profile producer. Standard library only.
"""
from functools import lru_cache
from itertools import combinations, permutations
import subprocess

def require(ok, message):
    if not ok:
        raise ValueError(message)

def g6_edges(s, n):
    chars = [ord(c) - 63 for c in s]
    require(chars[0] == n and len(chars) == 1 + (n*(n-1)//2+5)//6, 'bad graph6')
    result, k = set(), 0
    for b in range(n):
        for a in range(b):
            if chars[1+k//6] >> (5-k%6) & 1:
                result.add((a,b))
            k += 1
    return frozenset(result)

def matchings(n, ee):
    adj = [set() for _ in range(n)]
    for a,b in ee:
        adj[a].add(b); adj[b].add(a)
    def walk(available):
        if not available:
            yield ()
            return
        a = min(available)
        other = available - {a}
        for b in sorted(adj[a] & other):
            for rest in walk(other - {b}):
                yield ((a,b),) + rest
        yield from walk(other)
    return walk(frozenset(range(n)))

def covers(ee, selectable):
    """Minimum vertex cover restricted to selectable vertices; branch on edges."""
    ee = tuple(sorted(ee))
    incident = {v: sum(1<<i for i,e in enumerate(ee) if v in e) for v in selectable}
    @lru_cache(None)
    def solve(mask):
        if not mask:
            return ()
        i = (mask & -mask).bit_length()-1
        best = None
        for v in ee[i]:
            if v not in selectable:
                continue
            rest = solve(mask & ~incident[v])
            if rest is not None and (best is None or 1+len(rest) < len(best)):
                best = (v,) + rest
        return best
    return ee, solve

def graph_classes(geng,n):
    records = ['?'] if not n else subprocess.check_output([str(geng),'-q','-D4',str(n)],text=True).splitlines()
    pairs = tuple(combinations(range(n),2)); idx = {e:i for i,e in enumerate(pairs)}
    require(len(records) == len(set(records)), 'duplicate generator rows')
    expected = {m for m in range(1<<len(pairs))
                if all(sum(m>>i&1 for i,e in enumerate(pairs) if v in e) <= 4 for v in range(n))}
    covered = set(); result = []
    for s in records:
        ee = g6_edges(s,n)
        orbit = {sum(1<<idx[tuple(sorted((p[a],p[b])))] for a,b in ee)
                 for p in permutations(range(n))}
        require(not orbit & covered and orbit <= expected, 'bad generator classes')
        covered |= orbit; result.append((s,ee))
    require(covered == expected, 'incomplete generator coverage')
    return result,len(covered)

def check_pair(ee,packing,cover):
    cover = {tuple(sorted(e)) for e in cover}; used = set()
    require(cover <= ee and len(cover) <= 2*len(packing), 'bad pair cover cost')
    for t in packing:
        require(len(set(t)) == 3, 'bad triangle')
        te = set(combinations(sorted(t),2))
        require(te <= ee and not te & used, 'bad pair packing'); used |= te
    require(all(set(e)&{0,1} or e in cover for e in used), 'spent edge outside centers')
    for z in (0,1):
        neighbors = {b if a == z else a for a,b in ee if z in (a,b)}
        for a,b in combinations(sorted(neighbors),2):
            if (a,b) in ee:
                require(bool({tuple(sorted((z,a))),tuple(sorted((z,b))),(a,b)}&cover), 'uncovered marked triangle')
