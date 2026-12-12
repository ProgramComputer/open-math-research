"""Replay the page inequality from a previously verified tight-edge catalogue."""
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,json,subprocess,sys
HERE=Path(__file__).resolve().parent

def check_four(q,P,X):
    # This is the labelled seven-vertex core and the two private site graphs.
    E={(0,1)}|{(c,t) for c in (0,1) for t in range(2,7)}
    E.update((a,b) for a in (2,3,4) for b in (5,6))
    for c,(m,*contact) in enumerate(q):
        off=7+5*c
        E.update((off+a,off+b) for h,(a,b) in enumerate(combinations(range(5),2)) if m>>h&1)
        E.update((2+t,off+j) for t,row in enumerate(contact) for j in range(5) if row>>j&1)
        active={v for e in E for v in e if off<=v<off+5}
        E.update((c,v) for v in active)
    selected=set(map(tuple,X));used=set()
    assert selected<=E and len(X)==len(selected)<=2*len(P) and P
    for t in P:
        e=set(combinations(sorted(t),2))
        assert len(set(t))==len(t)==len(e)==3 and e<=E and e.isdisjoint(used)
        used|=e
    marks=used-selected
    assert marks and all(a in (0,1) for a,b in marks)
    for t in combinations(range(17),3):
        e=set(combinations(t,2))
        assert not(e<=E and e&marks) or e&selected

def run(pairs,args):
    with TemporaryDirectory() as tmp:
        work=Path(tmp);rows=work/'rows'
        with rows.open('w') as f:
            for a,b in pairs:print(*a,*b,file=f)
        exclusions=json.loads(args.exclusions.read_text())
        assert len(exclusions)==4 and all(rows0==list(map(list,pairs[id])) for id,rows0,P,X in exclusions)
        for _,q,P,X in exclusions:check_four(q,P,X)
        (work/'holes').write_text(' '.join(str(s[0]) for s in exclusions))
        paths=[]
        for k,path in enumerate(args.weights):
            raw=json.loads(path.read_text())
            w=raw['weights'] if isinstance(raw,dict) else raw
            assert all(type(v) is int and v>=0 for v in w)
            p=work/f'w{k}';p.write_text(' '.join(map(str,w)));paths.append(p)
            print('weights',k,path.name,flush=True)
        prog=work/'match'
        subprocess.run([args.cxx,'-O3','-std=c++20',HERE/'check.cpp','-o',prog],check=True)
        subprocess.run([prog,rows,work/'holes',work/'codes',work/'margins',*paths],check=True)
        if args.minimum is not None:
            margins=list(map(int,(work/'margins').read_text().split()))
            if margins!=args.minimum:raise ValueError(f'expected minima {args.minimum}, found {margins}')
        if args.signatures:
            def code(s):
                k,sides=s
                def side(v):
                    n,(mask,contacts)=v
                    word=4*n+mask
                    for z in contacts:word=4*word+z
                    return word if k==3 else word*4
                return (k*1024+side(sides[0]))*1024+side(sides[1])
            digits=list(map(int,(work/'codes').read_text().split()))
            assert digits==[code(sig) for sig in json.loads(args.signatures.read_text())]
            print('public signature order agrees exactly')
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    g=parser.add_mutually_exclusive_group(required=True)
    g.add_argument('--survivors',type=Path)
    g.add_argument('--tight-root',type=Path)
    parser.add_argument('--exclusions',type=Path,required=True)
    parser.add_argument('--weights',type=Path,nargs='+',required=True)
    parser.add_argument('--signatures',type=Path)
    parser.add_argument('--minimum',type=int,nargs='+',help='expected exact finite minima in weight-file order')
    parser.add_argument('--cxx',default='c++')
    a=parser.parse_args()
    if not __debug__:parser.error('enable Python assertions')
    if a.survivors:run(json.loads(a.survivors.read_text()),a)
    else:
        root=a.tight_root.resolve()
        sys.path.insert(0,str(root/'review'));sys.path.insert(0,str(root.parent/'missing-fork'))
        from catalogue import MISSING,check as domain
        from replay import compare_sites
        with TemporaryDirectory() as temp:
            w=Path(temp);_,_,exceptions=compare_sites(a.cxx,w,'k23',sorted(MISSING),root/'certificates/core-templates.txt.gz')
            domain(w/'sites.txt',exceptions,None,inspect_survivors=lambda ps:run(ps,a))
if __name__=='__main__':main()
