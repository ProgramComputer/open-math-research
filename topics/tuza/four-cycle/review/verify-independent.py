"""Independently regenerate the four-cycle side census and replay six concrete cores."""
import argparse
from itertools import combinations
import json
import os
from pathlib import Path
import shlex
import subprocess
import tempfile
from canonical import private_classes

HERE=Path(__file__).resolve().parent

def matchings(edges):
    result=[(set(),set())]
    for edge in edges:
        a,b=edge
        result += [(vertices|{a,b},matching|{edge}) for vertices,matching in result[:]
                   if a not in vertices and b not in vertices]
    return result

def singleton_costs():
    edges=[(1,c) for c in range(2,6)]+[(2,3),(3,4),(4,5),(2,5)]
    result={}
    for vertices,matching in matchings(edges):
        for qbits in range(32):
            q={v for v in range(1,6) if qbits>>(v-1)&1}
            if any(not q.intersection(edge) for edge in set(edges)-matching):continue
            spent=sum(1<<(c-2) for c in range(2,6) if c in vertices)
            covered=sum(1<<(c-2) for c in range(2,6) if c in q)
            state=16*spent+covered
            result[state]=min(result.get(state,99),len(q)-len(matching))
    return sorted(result.items())

def concrete_cores():
    edges=set(combinations(range(6),2))-{(2,4),(3,5)}
    triangles=[set(combinations(t,2)) for t in combinations(range(6),3)
               if set(combinations(t,2))<=edges]
    result=[]
    for row in json.loads((HERE.parent/'core-packings.json').read_text()):
        cover=set(map(tuple,row['cover']))
        used=[edge for t in row['packing'] for edge in combinations(t,2)]
        if (any(tuple(t)!=tuple(sorted(set(t))) or len(t)!=3 for t in row['packing'])
            or len(used)!=len(set(used)) or not set(used)<=edges or not cover<=edges
            or any(a>=2 and (a,b) not in cover for a,b in used)
            or any(not triangle.intersection(cover) for triangle in triangles)):
            raise ValueError('invalid concrete core')
        states=[]
        for v in (0,1):
            spent=sum(1<<(c-2) for c in range(2,6) if (v,c) in used)
            covered=sum(1<<(c-2) for c in range(2,6) if (v,c) in cover)
            states.append(16*spent+covered)
        result.append((*states,len(cover)-2*len(row['packing'])))
    return result

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    graphs=private_classes();singles=singleton_costs();cores=concrete_cores()
    rows=[(len(graphs),len(singles),len(cores)),*singles,*cores,*graphs]
    data=''.join(' '.join(map(str,row))+'\n' for row in rows)
    with tempfile.TemporaryDirectory() as tmp:
        binary=Path(tmp)/'independent-side-enumerator'
        subprocess.run([*shlex.split(os.environ.get('CXX','c++')),'-std=c++17','-O3',
                        str(HERE/'side-enumerator.cpp'),'-o',str(binary)],check=True)
        run=subprocess.run([str(binary)],input=data,text=True,capture_output=True,check=True)
    report=json.loads(run.stdout)
    report['private_classes_by_order']=[sum(row[0]==n for row in graphs) for n in range(7)]
    report['singleton_core_states']=len(singles)
    report['concrete_core_states']=cores
    report['boundary_coordinates']=len({i for a,b,_ in cores for i in (a,b)})
    if report['uncovered_ordered_pairs'] or not report['full_coordinate_frontier']:
        raise ValueError('incomplete independent coverage')
    text=json.dumps(report,indent=2)+'\n'
    if args.output:args.output.write_text(text)
    else:print(text,end='')

if __name__=='__main__':main()
