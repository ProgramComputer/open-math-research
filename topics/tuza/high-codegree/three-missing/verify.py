"""Check strict averaged budgets for all three seven-edge common-neighbor graphs."""
import argparse
from collections import Counter
from itertools import combinations, permutations
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent))
from exterior_sites import site_domain

SHAPES = {'triangle': ((0,1),(0,2),(1,2)), 'path4': ((0,1),(1,2),(2,3)),
          'path3edge': ((0,1),(1,2),(3,4))}


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def prepare(instance):
    shape = instance['shape']
    missing = set(SHAPES[shape])
    n = max(b for a,b in missing) + 1
    s = 7 - n
    need(s == instance['centers'] and missing == {(a-s,b-s) for a,b in instance['missing']},
         'wrong seven-vertex core')
    tips = range(n)
    symmetries = [p for p in permutations(tips)
                  if {tuple(sorted((p[a],p[b]))) for a,b in missing} == missing]
    present = {e for e in combinations(range(7), 2) if (e[0]-s,e[1]-s) not in missing}
    coefficients = Counter()
    base = total = 0
    for row in instance['templates']:
        weight = row['multiplicity']
        need(isinstance(weight,int) and weight >= 1, 'invalid template multiplicity')
        covered = set(map(tuple,row['selected']))
        need(len(covered)==len(row['selected']) and covered <= present, 'invalid selected edges')
        used = set()
        for t in row['packing']:
            edges = set(combinations(t,2))
            need(len(t)==3 and len(set(t))==3 and edges <= present and not edges & used,
                 'invalid initial packing')
            used.update(edges)
        need(all(a<s or (a,b) in covered for a,b in used), 'unselected spent tip edge')
        for t in combinations(range(7),3):
            edges = set(combinations(t,2))
            if edges <= present and t[0] < s:
                need(edges & covered, 'uncovered centered block triangle')
        for p in symmetries:
            total += weight
            base += weight * (len(covered)-2*len(row['packing']))
            for i in range(s):
                free = sum(1<<p[b] for b in tips if (i,s+b) not in used)
                unselected = sum(1<<p[b] for b in tips if (i,s+b) not in covered)
                coefficients[free,unselected] += weight
    need(sum(coefficients.values()) == s*total, 'averaging multiplicities')
    return s, missing, symmetries, total, base, coefficients


def check(instance, binary):
    s,missing,symmetries,total,base,coeff = prepare(instance)
    missing_mask = sum(1<<i for i,e in enumerate(combinations(range(7-s),2)) if e in missing)
    domain = list(site_domain(missing,symmetries))
    lines = [f'{s} {missing_mask} {total} {base} {len(coeff)}']
    lines.extend(f'{f} {q} {w}' for (f,q),w in sorted(coeff.items()))
    lines.extend(' '.join(map(str,row)) for row in domain)
    result = subprocess.run([binary],input='\n'.join(lines)+'\n',text=True,check=True,capture_output=True)
    output = result.stdout.splitlines()
    need(len(domain)==len(output), 'incomplete local table')
    largest = None
    exceptions = []
    counts = Counter()
    for site,line in zip(domain,output):
        bound,mode = map(int,line.split())
        if bound < total:
            need(mode==0, 'unexpected singleton')
            largest = bound if largest is None else max(largest,bound)
        else:
            need(mode in (1,2), 'missing singleton')
            exceptions.append({'site':list(site),'numerator':bound,'singleton':mode})
            counts[mode] += 1
    need(largest is not None, 'empty ordinary domain')
    return dict(shape=instance['shape'],center_count=s,types=len(domain),templates=len(instance['templates']),
                denominator=total,maximum_retained_numerator=largest,ordinary_singletons=counts[1],
                augmented_singletons=counts[2],exceptions=exceptions)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record',type=Path)
    parser.add_argument('--cxx',default='c++')
    args = parser.parse_args()
    instances = json.loads((HERE/'mixtures.json').read_text())
    need(len(instances)==3 and {r['shape'] for r in instances}==set(SHAPES), 'shape coverage')
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp)/'site-cost'
        subprocess.run([args.cxx,'-std=c++20','-O3',HERE/'site-cost.cpp','-o',binary],check=True)
        report = [check(instance,binary) for instance in instances]
    encoded = json.dumps(report,indent=2)+'\n'
    if args.record:
        args.record.write_text(encoded)
    else:
        need(encoded==(HERE/'results.json').read_text(),'recorded result differs')
    for family in report:
        print(family['shape'],family['types'],family['maximum_retained_numerator'],
              '<',family['denominator'],'apart from',len(family['exceptions']),'checked singletons')


if __name__ == '__main__':
    main()
