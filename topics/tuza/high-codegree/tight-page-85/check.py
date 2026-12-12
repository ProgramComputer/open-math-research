"""Verify a forbidden saturated page from the checked tight-edge pair catalogue."""
import argparse
from collections import Counter
import gzip
from itertools import combinations, permutations
import json
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
HIGH = HERE.parent
CENTERS = {0, 1, 2}
ANCHORS = ((3, 4, 5, 6, 7), (3, 4, 5, 6, 8), (3, 4, 5, 7, 8))
FOUR_PAIRS = tuple(combinations(range(4), 2))


def require(value, message):
    if not value:
        raise ValueError(message)


def edge(a, b):
    return (a,b) if a < b else (b,a)


def core_edges(cross, other):
    edges = {(0,1)} | {(v,t) for v in (0,1) for t in range(2,7)}
    edges |= {edge(v,t) for v in (2,6) for t in (3,4,5)}
    edges |= {(0,7),(1,8),(2,7),(2,8),(3,8),(4,8)}
    if cross:
        edges.add((7,8))
    for j in range(2):
        if other & (1 << j):
            edges.add((6,7+j))
    return edges


def core_signature(cross, other, packing, selection):
    edges = core_edges(cross,other)
    require(packing,'empty core packing')
    selected = set(map(tuple,selection))
    require(len(selected)==len(selection) and selected <= edges, 'bad core selection')
    used = set()
    for t in packing:
        sides = set(combinations(sorted(t),2))
        require(len(t)==len(set(t))==len(sides)==3 and CENTERS.intersection(t)
                and sides <= edges and not sides & used, 'invalid core packing')
        used |= sides
    require(all(CENTERS.intersection(e) for e in used-selected), 'unpaid packed rim')
    for t in combinations(range(9),3):
        sides = set(combinations(t,2))
        if CENTERS.intersection(t) and sides <= edges:
            require(sides & selected, 'uncovered centered triangle')
    profile = []
    for c, anchors in enumerate(ANCHORS):
        spokes = [edge(c,a) for a in anchors]
        profile.append(tuple(sum(1 << i for i,s in enumerate(spokes) if s in group)
                             for group in (used,selected)))
    return (*profile, len(selected)-2*len(packing))


def encode_wing(edges, vertices, anchors):
    def code(order):
        word = 0
        for i,v in enumerate(order):
            row = sum(1 << j for j,a in enumerate(anchors) if edge(a,v) in edges)
            word |= row << (5*i)
        for j,(a,b) in enumerate(FOUR_PAIRS):
            if edge(order[a],order[b]) in edges:
                word |= 1 << (20+j)
        return word
    require(len(vertices)==4 and len(anchors)==5, 'wrong wing dimensions')
    return min(code(p) for p in permutations(vertices))


def identify(rows, z, make_graph):
    edges = make_graph(rows)
    parents = []
    for c in (0,1):
        neighbors = [v for v in range(7+5*c,12+5*c) if edge(z,v) in edges]
        if len(neighbors) != 1:
            return None
        parents.append(neighbors[0])
    options = []
    for x,y in ((0,1),(1,0)):
        for rim in permutations((2,3,4)):
            p, q = parents[x], parents[y]
            if any(edge(t,p) in edges for t in rim):
                continue
            if [edge(t,q) in edges for t in rim] != [True,True,False]:
                continue
            labels = (x,y,z,*rim,11-z,p,q)
            other = sum(1 << j for j in range(2) if edge(labels[6],labels[7+j]) in edges)
            actual = {(a,b) for a,b in combinations(range(9),2) if edge(labels[a],labels[b]) in edges}
            require(actual==core_edges(0,other),'nine-vertex restriction mismatch')
            wings = []
            for c in (0,1):
                start = 7+5*labels[c]
                vertices = set(range(start,start+5))-set(labels)
                wings.append(encode_wing(edges, vertices, [labels[t] for t in ANCHORS[c]]))
            options.append((tuple(wings),labels,other))
    if options:
        wings, labels, other = min(options)
        return wings[0],wings[1],other
    return None


def read_data(name):
    with gzip.open(HERE/'data'/name,'rt') as f:
        return json.load(f)


def verify(rows, cxx):
    previous = runpy.run_path(str(HIGH/'tight-page-expansion/two-paths/check.py'))
    remaining = set(previous['reduce_pairs'](rows))
    require(len(remaining)==16085,'wrong predecessor domain')
    make_graph = runpy.run_path(str(HIGH/'tight-edge-matching/two-center/verify.py'))['graph']
    keys = dict(zip(previous['KEYS'],range(len(previous['KEYS']))))
    rootings = {}
    for i,pair in enumerate(rows):
        encoded = tuple(map(tuple,pair))
        if encoded not in remaining:
            continue
        for z in (5,6):
            match = identify(pair,z,make_graph)
            index = previous['PAGE']['outgoing'](*encoded,z-1,keys)
            require((match is not None)==(index==85),'disagreement with published signature')
            if match:
                rootings[i,z] = match
    require(len(rootings)==515 and len({i for i,z in rootings})==482,'wrong page family')
    require(Counter(o for a,b,o in rootings.values()) == {0:243,1:210,2:16,3:46},'wrong core geometries')
    seeds = read_data('cores.json.gz')
    assignments = read_data('assignments.json.gz')
    require(len(seeds)==len(assignments)==2 and all(len(x)==4 for x in seeds),'incomplete core banks')
    codes = sorted({v for a,b,o in rootings.values() for v in (a,b)})
    require(len(codes)==181,'wrong endpoint wing count')
    print('482 pairs, 515 rootings, 181 distinct endpoint wings',flush=True)
    with TemporaryDirectory() as directory:
        exe = Path(directory)/'wings'
        subprocess.run([cxx,'-std=c++20','-O3',str(HERE/'verify_wings.cpp'),'-o',str(exe)],check=True)
        run = subprocess.run([exe,'prices'],input='\n'.join(map(str,codes)),text=True,check=True,capture_output=True)
        prices = dict(zip(codes,(list(map(int,line.split())) for line in run.stdout.splitlines()),strict=True))
        require(all(len(p)==1024 and all(-4<=v<=4 for v in p) for p in prices.values()),'invalid wing price table')
        for cross in (0,1):
            profiles = [[core_signature(cross,other,*r) for r in bank] for other,bank in enumerate(seeds[cross])]
            used = set()
            lines = [str(len(rootings))]
            for i,z,subset in assignments[cross]:
                require((i,z) in rootings and (i,z) not in used,'invalid rooted assignment')
                used.add((i,z))
                a,b,other = rootings[i,z]
                offered = set()
                for j in subset:
                    require(type(j)==int and 0<=j<len(profiles[other]),'missing core witness')
                    x,y,hub,deficit = profiles[other][j]
                    cost = deficit+prices[a][32*x[0]+x[1]]+prices[b][32*y[0]+y[1]]
                    offered.add((*hub,cost))
                require(offered,'empty witness set')
                lines.append(' '.join(map(str,[len(offered),*(v for row in sorted(offered) for v in row)])))
            require(used==set(rootings),'incomplete rooted coverage')
            subprocess.run([exe,'pivots',str(cross)],input='\n'.join(lines),text=True,check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--survivors',type=Path,help='reuse the regenerated 100,119-row predecessor catalogue')
    parser.add_argument('--save-catalogue',type=Path)
    parser.add_argument('--cxx',default='c++')
    args = parser.parse_args()
    def consume(original):
        rows = [list(map(list,r)) for r in original]
        if args.save_catalogue:
            args.save_catalogue.write_text(json.dumps(rows,separators=(',',':'))+'\n')
        verify(rows,args.cxx)
    if args.survivors:
        consume(json.loads(args.survivors.read_text()))
        return
    matching = HIGH/'tight-edge-matching'
    sys.path.insert(0,str(matching/'review'))
    sys.path.insert(0,str(HIGH/'missing-fork'))
    from catalogue import MISSING, check
    from replay import compare_sites
    with TemporaryDirectory() as directory:
        tmp = Path(directory)
        _,_,exceptions = compare_sites(args.cxx,tmp,'k23',sorted(MISSING),matching/'certificates/core-templates.txt.gz')
        check(tmp/'sites.txt',exceptions,None,inspect_survivors=consume)


if __name__=='__main__':
    main()
