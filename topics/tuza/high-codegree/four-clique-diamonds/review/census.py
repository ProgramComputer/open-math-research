"""Regenerate the component census and compare every graph6 string and vulnerable-role bit."""
import argparse
import gzip
import json
from pathlib import Path
from subprocess import PIPE, Popen, run
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('geng',help='path to nauty geng')
    p.add_argument('--cxx',default='c++')
    p.add_argument('--ordinary',type=Path,default=HERE.parent/'bad-pairs/input.jsonl')
    p.add_argument('--quarter',type=Path,required=True,help='published vulnerable.jsonl.gz or original quarter-final.jsonl')
    a=p.parse_args()
    base={json.loads(l)[0] for l in a.ordinary.read_text().splitlines()}
    with (gzip.open(a.quarter,'rt') if a.quarter.suffix=='.gz' else a.quarter.open()) as f:
        weights={row[0]:row[1] for row in map(json.loads,f)}
    B=set();W={}
    with TemporaryDirectory() as folder:
        binary=Path(folder)/'census'
        run([a.cxx,'-std=c++20','-O3',HERE/'census.cpp','-o',binary],check=True)
        for n in range(3,12):
            with Popen([a.geng,'-q','-c','-d2','-D5',str(n)],stdout=PIPE) as gen:
                out=run([binary,str(n)],stdin=gen.stdout,stdout=PIPE,check=True,text=True)
                gen.stdout.close()
                if gen.wait()!=0:raise RuntimeError('geng failed')
            for r in out.stdout.splitlines():
                t,s,*mask=r.split()
                if t=='B' and s not in B:B.add(s)
                elif t=='W' and s not in W:W[s]=int(mask[0])
                else:raise ValueError('duplicate or unknown census row')
    if B!=base or W!=weights:raise ValueError('ordinary graph6 codes or weighted role masks differ')
    print(len(B),'baseline and',len(W),'weighted graph6 codes with exact vulnerable port masks')
if __name__=='__main__':main()
