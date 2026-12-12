"""Verify the fully spiked four-center reduction from its short certificates."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CENTERS = tuple(range(4))
PAIRS = tuple(combinations(CENTERS, 2))
EDGES = tuple(e for e in combinations(range(6), 2) if e != (4, 5))


def require(value, reason):
    if not value:
        raise ValueError(reason)


def records(name):
    return [tuple(map(int, l.split())) for l in (HERE / name).read_text().splitlines()]


def pair(a, b):
    return tuple(sorted((a, b)))


@cache
def canonical(occupied, blocked, paid):
    require(occupied & blocked == occupied, 'occupied but unblocked spoke')

    def rename(mask, permutation):
        return (mask & 3) | sum((4 << k) for j, k in enumerate(permutation) if mask & (4 << j))

    return min(
        (rename(occupied, p) * 32 + rename(blocked, p)) * 32 + rename(paid, p)
        for p in permutations(range(3))
    )


def templates(states):
    edge_set = set(EDGES)
    for i, (a, b) in enumerate(PAIRS):
        edge_set.update((pair(a, 6+i), pair(b, 6+i)))
    triangles = [frozenset(combinations(t, 2)) for t in combinations(range(12), 3)
                 if set(combinations(t, 2)) <= edge_set]
    packings = {frozenset()}
    for t in triangles:
        if max(max(e) for e in t) < 6:
            packings |= {p | t for p in packings if not p & t}
    bank = set()
    for row in records('templates.tsv'):
        require(len(row) == 16, 'invalid template length')
        d, *ids = row[:5]
        x, p, spike = row[5:8]
        purchases, order = row[8:12], row[12:16]
        require(all(0 <= n < (1<<14) for n in (x,p)) and 0 <= spike < 64
                and all(0 <= n < 8 for n in purchases), 'invalid mask')
        require(sorted(order) == list(CENTERS), 'invalid center order')
        bought = {e for k,e in enumerate(EDGES) if x >> k & 1}
        packed = frozenset(e for k,e in enumerate(EDGES) if p >> k & 1)
        require(packed in packings, 'invalid core packing')
        size = len(packed) // 3
        for j, (a,b) in enumerate(PAIRS):
            if spike >> j & 1:
                t = frozenset(combinations((a,b,6+j),2))
                require(not packed & t, 'spike triangle packing collision')
                packed |= t
                size += 1
        anchors = []
        for i in CENTERS:
            spokes = [pair(i,4), pair(i,5)]
            for j,(a,b) in enumerate(PAIRS):
                if i in (a,b):
                    k = len(spokes)-2
                    e = pair(i,6+j)
                    if purchases[i] >> k & 1:
                        bought.add(e)
                    spokes.append(e)
            anchors.append(spokes)
        require(bought or packed, 'empty initial template')
        require(len(bought)-2*size == d, 'wrong initial budget')
        uncovered = set().union(*(t for t in triangles if not bought & t))
        require(not uncovered & packed, 'missed central triangle meets packing')
        coords = []
        for spokes in anchors:
            def mask(edges):
                return sum(1 << j for j,e in enumerate(spokes) if e in edges)
            coords.append(canonical(mask(packed), mask(uncovered | packed), mask(bought)))
        require([coords[i] for i in order] == [states[k] for k in ids], 'wrong boundary state')
        require(tuple(row[:5]) not in bank, 'duplicate prescribed rule')
        bank.add(tuple(row[:5]))
    return bank


def regenerate(cxx):
    with TemporaryDirectory() as temp:
        work = Path(temp)
        for source in ('domain','prices'):
            subprocess.run([cxx, '-std=c++20', '-O3', HERE/(source+'.cpp'), '-o', work/source], check=True)
        with subprocess.Popen([work/'domain'], stdout=subprocess.PIPE) as raw:
            table = subprocess.run([work/'prices', HERE/'states.tsv'], stdin=raw.stdout,
                                   stdout=subprocess.PIPE, text=True, check=True)
            raw.stdout.close()
            require(raw.wait() == 0, 'domain generation failed')
    return [tuple(map(int,l.split())) for l in table.stdout.splitlines()]


def replay(table, states, bank):
    keylist = records('maximal-groups.tsv')
    require(len(keylist) == len(set(keylist)) == 279, 'invalid maximal family')
    W = {row[:7]: row[8:] for row in table}
    require(len(W) == len(table) == 991 and sum(row[7] for row in table) == 109192,
            'unexpected raw partition')
    vec = [W[k] for k in keylist]
    require(all(len(v)==len(states) for v in W.values()), 'incomplete cost row')
    for k, v in W.items():
        require(any(all(x<=y for x,y in zip(v,m)) for m in vec), ('missing dominator',k))
    groups = {}
    inverse = {}
    for i,*members in records('groups.tsv'):
        s = frozenset(members)
        require(len(s) == len(members) and s and max(s)<len(keylist) and min(s)>=0
                and i not in groups and s not in inverse, 'invalid group')
        groups[i] = s
        inverse[s] = i
    require(groups[0] == frozenset(range(len(keylist))), 'incorrect root domain')
    steps = {}
    for line in (HERE/'nodes.tsv').read_text().splitlines():
        parts = line.split()
        t = tuple(map(int,parts[:4]))
        require(t not in steps and list(t)==sorted(t) and all(j in groups for j in t), 'invalid node')
        steps[t] = parts[4],tuple(map(int,parts[5:]))
    index={k:i for i,k in enumerate(states)}
    @cache
    def parts(g,k):
        levels={}
        for i in groups[g]:
            levels.setdefault(vec[i][index[k]],set()).add(i)
        return {v:frozenset(h) for v,h in levels.items()}
    seen=set()
    used=set()
    @cache
    def visit(t):
        require(t in steps, ('missing decision',t))
        mode,row = steps[t]
        seen.add(t)
        if mode=='B':
            require(len(row)==3, 'invalid binary split')
            a,u,v=row
            require(0<=a<4 and not groups[u]&groups[v] and groups[u]|groups[v]==groups[t[a]], 'invalid partition')
            for j in (u,v):
                child=list(t)
                child[a]=j
                visit(tuple(sorted(child)))
            return
        require(mode in ('S','L') and row in bank, 'unverified cost rule')
        used.add(row)
        d,*cs=row
        domains=[parts(g,k) for g,k in zip(t,cs)]
        if mode=='L':
            require(d+sum(max(d) for d in domains)<=0, 'positive terminal budget')
            return
        for values in product(*domains):
            if d+sum(values)<=0:
                continue
            child=tuple(inverse[h[v]] for h,v in zip(domains,values))
            require(any(len(groups[j])<len(groups[g]) for j,g in zip(child,t)), 'unchanged split')
            visit(tuple(sorted(child)))
    visit((0,0,0,0))
    require(seen == set(steps) and used == bank, 'unused rules or tree nodes')
    return Counter(steps[t][0] for t in seen)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cxx',default='c++')
    args=parser.parse_args()
    entries=records('states.tsv')
    states=dict(entries)
    require(len(states)==len(entries)==45 and tuple(states)==tuple(sorted(states)), 'state keys')
    for k,q in entries:
        require(0<=q<32768 and q==canonical(q>>10,(q>>5)&31,q&31),'noncanonical state')
    bank=templates(states)
    table=regenerate(args.cxx)
    counts=replay(table,states,bank)
    print('54596 raw wings; 109192 tip orders; 991 groups; 279 dominating cost vectors')
    print(f'{len(states)} boundary states; {len(bank)} checked oriented core templates')
    print(f'{sum(counts.values())} decisions; {counts["S"]} cost splits; {counts["B"]} binary splits; {counts["L"]} terminal bounds; no gaps')


if __name__=='__main__':
    main()
