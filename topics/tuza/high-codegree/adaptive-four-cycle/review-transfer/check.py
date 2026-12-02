"""Portable independent augmented-cost, dominance and adaptive-tree replay.

Requires Python3.10+ and C++20. Default is offline and read-only; only explicit
--output requests a persistent write. Domain completeness/singleton removals
are the separate review-sites prerequisite, compared by exact retained keys.
"""
import argparse
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
PACKAGE=HERE.parent

def need(ok,message):
    if not ok:raise RuntimeError(message)

def table_rows(text):
    rows={}
    for line in text.splitlines():
        values=list(map(int,line.split()))
        if values[5]:continue
        need(len(values)==262,'table row length')
        key=tuple(values[:5]);need(key not in rows,'duplicate table key')
        rows[key]=tuple(values[6:])
    return rows

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--retained',type=Path,default=PACKAGE/'review-sites/retained-sites.json')
    parser.add_argument('--certificates',type=Path,default=PACKAGE/'certificates')
    parser.add_argument('--compare-table',type=Path)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    started=time.monotonic()
    records=json.loads(args.retained.read_text())
    keys=[tuple(row[1:]) if isinstance(row,list) else (row['site'],*row['parents']) for row in records]
    need(len(keys)==11085 and len(set(keys))==len(keys) and all(len(k)==5 for k in keys),
         'retained prerequisite keys')
    frozen=[tuple(map(int,line.split()[:5])) for line in
            (args.certificates/'dominators.txt').read_text().splitlines()]
    need(len(frozen)==len(set(frozen)) and set(keys)==set(frozen),'domain/retained domination-key mismatch')
    spec=importlib.util.spec_from_file_location('independent_tree_replay',HERE/'tree.py')
    tree=importlib.util.module_from_spec(spec);spec.loader.exec_module(tree)
    result={'verdict':'pass','formal_verification':'none; no Lean or Rocq proof',
            'review':'agent-assisted non-blind independent numeric/local and global transfer review',
            'read_only_default':True,
            'domain_prerequisite':'review-sites: independent42,684-type census and31,599 positive singleton removals',
            'exact_retained_key_comparison':11085}
    with tempfile.TemporaryDirectory(prefix='adaptive-four-cycle-review-') as temp:
        temp=Path(temp);binaries={}
        for name in ('local','domination'):
            binary=temp/name
            subprocess.run(['c++','-std=c++20','-O3',str(HERE/(name+'.cpp')),'-o',str(binary)],check=True)
            binaries[name]=binary
        source=''.join(' '.join(map(str,key))+'\n' for key in keys)
        proc=subprocess.run([str(binaries['local']),'--generate'],input=source,text=True,
                            capture_output=True,check=True)
        counts=list(map(int,proc.stderr.split()))
        need(len(counts)==8 and counts[0]==11085 and counts[1]==0 and counts[2]==11085*256,
             'local positive recipe census')
        need(counts[3]+counts[4]==counts[2],'full/partial recipe count')
        prices=temp/'prices.txt';prices.write_text(proc.stdout)
        result['local_recipes']=dict(sites=counts[0],boundary_states=256,direct_recipes=counts[2],
            full=counts[3],partial=counts[4],using_tip_two_parent_triangles=counts[5],
            multi_parent_obligations_checked=counts[7],
            every_recipe_expanded_in_original_site_graph=True)
        if args.compare_table:
            own=table_rows(proc.stdout);external=table_rows(args.compare_table.read_text())
            need(own==external,'independent complete price table differs')
            result['optional_price_table_comparison']={'exact_equal_sites':len(own),
                'direct_cost_equalities':len(own)*256,'external_sha256':sha256(args.compare_table.read_bytes()).hexdigest()}
        dom=subprocess.check_output([str(binaries['domination']),str(prices),
                  str(args.certificates/'maximal-sites.txt'),str(args.certificates/'dominators.txt')],text=True)
        values=list(map(int,dom.split()))
        need(len(values)==9 and values[:4]==[11085,8,14643,88680] and values[8]==88680,
             'domination witness coverage')
        result['domination']=dict(retained_sites=values[0],tip_group_order=values[1],maximal_rows=values[2],
            oriented_instances=values[3],distinct_profiles=values[4],independently_searched_witnesses=values[5],
            independent_witness_coordinate_checks=values[6],witness_checksum=str(values[7]),
            frozen_witnesses_directly_verified=values[8],frozen_witness_coordinate_checks=values[8]*256)
        result['adaptive_tree']=tree.check(prices,args.certificates)
    files=[HERE/name for name in ('check.py','local.cpp','domination.cpp','tree.py')]
    files+=[args.retained]+list(sorted(args.certificates.iterdir()))
    result['file_sha256']={str(p.relative_to(PACKAGE)) if p.is_relative_to(PACKAGE) else str(p):
                           sha256(p.read_bytes()).hexdigest() for p in files if p.is_file()}
    result['python']=sys.version.split()[0]
    result['compiler']=subprocess.check_output(['c++','--version'],text=True).splitlines()[0]
    result['elapsed_seconds']=round(time.monotonic()-started,3)
    output=json.dumps(result,indent=2)+'\n'
    if args.output:args.output.write_text(output)
    print(output,end='')

if __name__=='__main__':main()
