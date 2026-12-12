"""Verify the two-flow and saturated-pair cut inequalities from the original local graphs."""
from collections import Counter
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import gzip
import json
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent
HIGH = PREVIOUS.parent
MATCHING = HIGH / 'tight-edge-matching'
PAGE = runpy.run_path(str(PREVIOUS / 'check.py'))
OBSERVER = runpy.run_path(str(PREVIOUS / 'unmatched/verify.py'))
DATA = HERE / 'data'
SIGNATURES = PREVIOUS / 'review/signatures.json'
KEYS = tuple(PAGE['freeze'](s) for s in json.loads(SIGNATURES.read_text()))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load_potential(name, scale, saturated=False):
    record = json.loads((DATA / name).read_text())
    vector = record['weights']
    require(record['scale'] == scale and len(vector) == len(KEYS) == 92 and
            max(vector) == scale and all(type(x) is int and 0 <= x <= scale for x in vector),
            'invalid potential')
    table = dict(zip(KEYS, vector))
    if saturated:
        positive = [sig for sig, w in table.items() if w]
        require(len(positive) == 14 and all(all(s[0] == 4-k for s in sides) for k,sides in positive),
                'invalid saturated family')
    return table


def reduce_pairs(rows):
    # Check the literal packing and selected edges, independently of how they were found.
    checker = runpy.run_path(str(MATCHING / 'two-center/verify.py'))
    available = {i for i, pair in enumerate(rows) if all(PAGE['eligible'](tuple(s)) for s in pair)}
    require(len(rows) == 100119 and len(available) == 98321, 'upstream catalogue differs')
    def remove(record):
        i, pair, packing, selected = record
        require(i in available and rows[i] == list(map(list, pair)), 'wrong row for reduction')
        checker['literal'](checker['graph'](pair), packing, selected)
        available.remove(i)
    for record in json.loads((HIGH / 'four-clique-diamonds/certificates/tight-exclusions.json').read_text()):
        # The predecessor's four records only cover triangles touching actual marks.
        i,pair,P,X = record
        require(i in available and rows[i] == pair, 'wrong Hall exclusion')
        replay = runpy.run_path(str(HIGH / 'four-clique-diamonds/review/tight.py'))
        replay['check_literal'](tuple(map(tuple,pair)),P,X)
        available.remove(i)
    count = 0
    with gzip.open(DATA / 'reductions.jsonl.gz', 'rt') as records:
        for line in records:
            remove(json.loads(line)); count += 1
    require(count == 82232 and len(available) == 16085, 'unexpected residual domain')
    print(f'{count} additional literal reductions, {len(available)} remaining pairs', flush=True)
    return [tuple(map(tuple, rows[i])) for i in sorted(available)]


def pair_bounds(pairs, tables):
    numbered = dict(zip(KEYS, range(len(KEYS))))
    seen = set()
    for a,b in pairs:
        seen.update(PAGE['outgoing'](a,b,j,numbered) for j in range(1,6))
    require(len(seen) == 71, 'wrong hard signature support')
    for table, expected, ties in zip(tables,(48,6),(26,45)):
        @cache
        def profile(site):
            return PAGE['matching_weights_for'](site,table)
        hist = Counter()
        for a,b in pairs:
            outgoing = sum(PAGE['outgoing'](a,b,j,table) for j in range(1,6))
            incoming = max(x+y for s,x in profile(a).items() for t,y in profile(b).items() if not s&t)
            hist[outgoing-incoming] += 1
        require(min(hist)==expected and hist[expected]==ties, 'wrong minimum surplus')
        print(f'Minimum surplus {expected}, attained at {ties} pairs', flush=True)
    return seen


def five_marks(g, roles):
    n = len(g)
    options = {}
    for x in range(n):
        for y in OBSERVER['bits'](g[x] & (~0 << (x+1))):
            z = roles.get(OBSERVER['visible_signature'](g,x,y))
            if z is not None:
                options[x,y] = z
    def visit(free, chosen):
        if len(chosen)==5:
            yield tuple(sorted(chosen)); return
        if free.bit_count()<2*(5-len(chosen)):
            return
        x = (free & -free).bit_length()-1
        rest = free ^ (1<<x)
        for y in OBSERVER['bits'](g[x] & rest):
            if (x,y) in options:
                yield from visit(rest^(1<<y), chosen+(options[x,y],))
        yield from visit(rest, chosen)
    yield from visit((1<<n)-1, ())


def unmatched_bound(seen, table, cxx, geng):
    # Convert from the file's simultaneous common-neighbor order to the second
    # signature implementation, then keep only types actually emitted by a residual pair.
    role = {}
    for i in sorted(seen):
        k, sides = KEYS[i]; encoded = []
        for length,(internal,contacts) in sides:
            masks = tuple(sorted(sum(1<<j for j,row in enumerate(contacts) if row>>u&1) for u in range(length)))
            encoded.append((masks,bool(internal)))
        key = OBSERVER['canonical_signature'](k,*encoded)
        require(key not in role, 'duplicate hard signature'); role[key] = i
    counts = Counter(); multisets = set()
    with TemporaryDirectory(prefix='tuza-two-observers-') as directory:
        binary = Path(directory)/'filter'
        subprocess.run([cxx,'-O3','-std=c++20',PREVIOUS/'unmatched/filter.cpp','-o',binary],check=True)
        for n in (10,11):
            with subprocess.Popen([geng,'-q','-d2','-D5',str(n)],stdout=subprocess.PIPE) as generator:
                filtered = subprocess.run([binary,str(n),'--all-ordinary'],stdin=generator.stdout,
                                          stdout=subprocess.PIPE,text=True,check=True)
                generator.stdout.close()
                require(generator.wait()==0,'graph generator failed')
            for code in filtered.stdout.splitlines():
                marks = list(five_marks(OBSERVER['graph6'](code),role))
                counts['links'] += bool(marks); counts['markings'] += len(marks)
                multisets.update(marks)
    maximum = max(sum(table[KEYS[i]] for i in m) for m in multisets)
    require(counts=={'links':6024,'markings':9800} and len(multisets)==4882 and maximum==96,
            'unmatched census differs')
    print(f'{counts["links"]} links, {counts["markings"]} five-edge markings, '
          f'{len(multisets)} multisets, maximum terminal weight {maximum}')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--survivors',type=Path)
    parser.add_argument('--save-catalogue',type=Path)
    parser.add_argument('--geng',default='geng')
    parser.add_argument('--cxx',default='c++')
    args=parser.parse_args()
    tables=[load_potential('routes.json',24),load_potential('saturated.json',5,True)]
    def consume(original):
        rows=[list(map(list,r)) for r in original]
        if args.save_catalogue:args.save_catalogue.write_text(json.dumps(rows,separators=(',',':'))+'\n')
        seen=pair_bounds(reduce_pairs(rows),tables)
        unmatched_bound(seen,tables[0],args.cxx,args.geng)
    if args.survivors:
        consume(json.loads(args.survivors.read_text()));return
    sys.path.insert(0,str(MATCHING/'review'))
    sys.path.insert(0,str(HIGH/'missing-fork'))
    from catalogue import MISSING,check
    from replay import compare_sites
    with TemporaryDirectory(prefix='tuza-two-paths-') as directory:
        tmp=Path(directory)
        _,_,exceptions=compare_sites(args.cxx,tmp,'k23',sorted(MISSING),MATCHING/'certificates/core-templates.txt.gz')
        check(tmp/'sites.txt',exceptions,None,inspect_survivors=consume)


if __name__=='__main__':
    main()
