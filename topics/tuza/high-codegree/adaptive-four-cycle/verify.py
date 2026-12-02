"""Verify the adaptive reductions of a seven-vertex block missing a four-cycle."""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CERT = HERE/'certificates'
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent))
from exterior_sites import site_domain

TIPS = range(4)
MISSING = {(0,1), (1,2), (2,3), (0,3)}
SYMMETRIES = [p for p in permutations(TIPS)
              if {tuple(sorted((p[a],p[b]))) for a,b in MISSING} == MISSING]
EDGES = [e for e in combinations(range(7),2) if (e[0]-3,e[1]-3) not in MISSING]
BITS = {e:1<<i for i,e in enumerate(EDGES)}
TRIANGLES = [sum(BITS[e] for e in combinations(t,2)) for t in combinations(range(7),3)
             if set(combinations(t,2)) <= BITS.keys()]
RIMS = sum(bit for (a,b),bit in BITS.items() if a>=3)


def need(ok,reason):
    if not ok:
        raise ValueError(reason)


def integer_rows(name):
    return [tuple(map(int,line.split())) for line in (CERT/name).read_text().splitlines()]


def permute(mask,p):
    return sum(1<<p[i] for i in TIPS if mask >> i & 1)


COORDINATES = [[16*permute(f,p)+permute(q,p) for f in range(16) for q in range(16)]
               for p in SYMMETRIES]


@cache
def decomposes(mask):
    return mask==0 or any(t&mask==t and decomposes(mask^t) for t in TRIANGLES)


def core_templates():
    result = []
    for selected,packed in json.loads((CERT/'cores.json').read_text()):
        need(0 <= selected < 1<<len(EDGES) and 0 <= packed < 1<<len(EDGES), 'invalid mask')
        need(decomposes(packed) and not (RIMS & packed & ~selected), 'invalid initial packing')
        need(all(t&selected for t in TRIANGLES), 'uncovered block triangle')
        base = selected.bit_count()-2*(packed.bit_count()//3)
        keys = []
        for i in range(3):
            free = sum(1<<b for b in TIPS if not packed & BITS[i,3+b])
            unselected = sum(1<<b for b in TIPS if not selected & BITS[i,3+b])
            keys.append(16*free+unselected)
        result.append((base,keys))
    return result


def evaluate(cxx):
    domain = list(site_domain(MISSING,SYMMETRIES))
    inputs = ''.join(' '.join(map(str,r))+'\n' for r in domain)
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp)/'site-cost'
        subprocess.run([cxx,'-std=c++20','-O3',HERE/'site-cost.cpp','-o',binary],check=True)
        proc = subprocess.run([binary],input=inputs,capture_output=True,text=True,check=True)
    lines = proc.stdout.splitlines()
    need(len(lines)==len(domain),'incomplete site evaluation')
    retained = {}
    counts = Counter()
    for site,line in zip(domain,lines):
        mode,*prices = map(int,line.split())
        need(mode in (0,1,2) and len(prices)==(0 if mode else 256),'malformed site evaluation')
        counts[mode] += 1
        if not mode:
            retained[site] = prices
    return retained,counts


def dominating_rows(retained):
    upper = []
    for *data,orientation in integer_rows('maximal-sites.txt'):
        need(tuple(data) in retained and 0<=orientation<len(COORDINATES),'unknown bounding row')
        costs = retained[tuple(data)]
        upper.append(tuple(costs[k] for k in COORDINATES[orientation]))
    need(len(upper)==len(set(upper)),'duplicate bounding row')
    seen = set()
    for row in integer_rows('dominators.txt'):
        data,indices = row[:5],row[5:]
        need(data in retained and data not in seen and len(indices)==8,'invalid domination row')
        seen.add(data)
        costs = retained[data]
        for mapping,index in zip(COORDINATES,indices):
            need(0<=index<len(upper) and all(costs[k]<=b for k,b in zip(mapping,upper[index])),
                 'failed coordinatewise domination')
    need(seen==retained.keys(),'incomplete domination')
    return upper


def partition_masks(upper):
    # For each coordinate and value store the actual set of bounding-row indices.
    width = (len(upper)+7)//8
    columns = []
    for costs in zip(*upper):
        bits = {v:bytearray(width) for v in set(costs)}
        for i,v in enumerate(costs):
            bits[v][i//8] |= 1<<(i%8)
        columns.append({v:int.from_bytes(b,'little') for v,b in bits.items()})
    return columns


def check_boxes(upper,templates):
    columns = partition_masks(upper)
    groups = [(1<<len(upper))-1]
    restrictions = {}
    for parent,k,v in json.loads((CERT/'groups.json').read_text()):
        need(0<=parent<len(groups) and 0<=k<256 and v in columns[k],'invalid restriction')
        mask = groups[parent] & columns[k][v]
        key = parent,k,v
        need(mask and mask!=groups[parent] and key not in restrictions,'improper restriction')
        restrictions[key] = len(groups)
        groups.append(mask)
    decisions = {}
    for a,b,c,mode,index in json.loads((CERT/'decisions.json').read_text()):
        key = a,b,c
        need(0<=a<=b<=c<len(groups) and key not in decisions and mode in ('S','L')
             and 0<=index<len(templates),'invalid decision')
        decisions[key] = mode,index
    used = set()
    @cache
    def visit(key):
        need(key in decisions,'missing positive child')
        mode,index = decisions[key]
        base,coordinates = templates[index]
        levels = [[v for v,mask in columns[k].items() if mask&groups[g]]
                  for g,k in zip(key,coordinates)]
        used.add(key)
        if mode=='L':
            need(base+sum(max(values) for values in levels)<=0,'invalid leaf budget')
            return 0
        depth = 0
        for actual in product(*levels):
            if base+sum(actual)<=0:
                continue
            child = []
            for g,k,v in zip(key,coordinates,actual):
                mask = groups[g] & columns[k][v]
                child.append(g if mask==groups[g] else restrictions[g,k,v])
            successor = tuple(sorted(child))
            need(sum(groups[g].bit_count() for g in successor) <
                 sum(groups[g].bit_count() for g in key),'nondecreasing recursion')
            depth = max(depth,1+visit(successor))
        return depth
    depth = visit((0,0,0))
    need(used==decisions.keys(),'unreachable decision')
    return dict(boxes=len(used),direct_leaves=sum(m=='L' for m,i in decisions.values()),
                groups=len(groups),maximum_depth=depth)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cxx',default='c++')
    parser.add_argument('--record',type=Path)
    args = parser.parse_args()
    templates = core_templates()
    retained,counts = evaluate(args.cxx)
    upper = dominating_rows(retained)
    report = dict(site_types=sum(counts.values()),ordinary_singletons=counts[1],
                  augmented_singletons=counts[2],retained=len(retained),orientations=len(SYMMETRIES),
                  bounding_rows=len(upper),ordered_bounding_triples=len(upper)**3,
                  templates=len(templates),**check_boxes(upper,templates))
    encoded = json.dumps(report,indent=2)+'\n'
    if args.record:
        args.record.write_text(encoded)
    else:
        need(encoded==(HERE/'results.json').read_text(),'recorded output differs')
    print(encoded,end='')


if __name__=='__main__':
    main()
