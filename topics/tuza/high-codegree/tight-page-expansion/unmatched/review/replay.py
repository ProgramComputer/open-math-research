"""Independent raw link enumeration, outside-page identification, and guaranteed ambient reductions."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path
from subprocess import PIPE, Popen, run
from tempfile import TemporaryDirectory
import json

HERE=Path(__file__).resolve().parent


def insist(test,message):
    if not test:raise ValueError(message)


def weights(path):
    weights=json.loads((HERE.parents[1]/'review/exact.json').read_text())['weights']
    sigs=json.loads((HERE.parents[1]/'review/signatures.json').read_text())
    def side(v,k):
        n,(i,contacts)=v
        a=4*n+i
        for s in contacts:a=4*a+s
        return a if k==3 else 4*a
    options=[(k*1024+side(a,k))*1024+side(b,k) for k,(a,b) in sigs]
    insist(options==sorted(set(options)) and len(options)==len(weights)==92 and max(weights)==36,'signature table')
    return ''.join(f'{d} {v}\n' for d,v in zip(options,weights))


def neighbors(E,x):
    return {b if a==x else a for a,b in E if x in (a,b)}


def literal(row):
    val,n,code,M,groups,centers,w=row
    insist(len(M)==5 and len({a for e in M for a in e})==10,'five distinct matching edges')
    bits=''.join(f'{ord(c)-63:06b}' for c in code[1:])
    E0={e for e,bit in zip(((i,j) for j in range(n) for i in range(j)),bits) if bit=='1'}
    insist(ord(code[0])-63==n and n in centers,'exact observer missing')
    outside={v:old for v,old in enumerate(groups,n+1) if v in centers}
    known={n:set(range(n)),**{v:set(old) for v,old in outside.items()}}
    insist(set(known)==set(centers),'unknown marked center')
    E=E0.union(*(set((a,v) for a in ns) for v,ns in known.items()))
    X=set(map(tuple,w['X']));P=w['P'];used=set()
    insist(X<=E and len(X)==len(w['X']) and P,'selection or empty packing')
    for t in P:
        q=set(combinations(sorted(t),2))
        insist(len(t)==len(set(t))==len(q)==3 and q<=E and not q&used,'invalid packing')
        used|=q
    marks=used-X
    insist(bool(marks),'no marked edge')
    for a,b in marks:
        cs=set(centers)&{a,b}
        insist(len(cs)==1,'mark outside enumerated centers')
        c=next(iter(cs));other=b if a==c else a
        insist(other in known[c] and other<n,'unexpected spoke shape')
        for u in known[c]&neighbors(E0,other):
            insist(X&set(combinations(sorted((c,other,u)),2)),'old marked triangle uncovered')
    reserve=0;type10=False
    for c,old in outside.items():
        if len(old)==10 and n==10 and all(len(neighbors(E0,v))==5 for v in old):
            # Its only possible extra neighbor has no edge into its 10 existing
            # neighbors, as each spoke already has all five common neighbors.
            type10=True
        else:reserve+=11-len(old)
    insist(reserve==w['paid'] and len(X)+reserve<=2*len(P),'unknown-spoke reserve')
    print(code,val,'packing',len(P),'known selected',len(X),'additional spoke budget',reserve,'degree-ten twin',type10)
    marks_flat=tuple(q for z in M for q in z)
    masks=tuple(sorted(sum(1<<i for i in g) for g in groups))
    return code,val,marks_flat,masks


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('geng',help='nauty geng executable')
    p.add_argument('--cxx',default='c++')
    p.add_argument('--weights-directory',type=Path,default=HERE)
    p.add_argument('--examples',type=Path,default=HERE/'five.json')
    args=p.parse_args()
    with TemporaryDirectory() as temp:
        root=Path(temp)
        for name in ['census','glue']:
            run([args.cxx,'-O3','-std=c++20',HERE/f'{name}.cpp','-o',root/name],check=True)
        prices=root/'prices';prices.write_text(weights(args.weights_directory))
        inputs=[]
        for n in (10,11):
            # Disconnected graph6 entries are deliberately included.
            with Popen([args.geng,'-q','-d2','-D5',str(n)],stdout=PIPE) as g:
                out=run([root/'census',str(n),prices],stdin=g.stdout,stdout=PIPE,text=True,check=True)
                g.stdout.close()
                insist(g.wait()==0,'geng failure')
            inp=out.stdout.splitlines();insist(len(inp)==len(set(inp)) and len(inp)=={10:107,11:603}[n],'unexpected marked cases')
            inputs.extend(inp)
        result=run([root/'glue'],input=''.join(s+'\n' for s in inputs),text=True,stdout=PIPE,check=True)
        all_patterns=set()
        for line in result.stdout.splitlines():
            name,v,*bits=line.split()
            z=tuple(map(int,bits))
            key=(name,int(v),z[:10],z[10:])
            insist(key not in all_patterns,'repeated gluing')
            all_patterns.add(key)
        recorded=json.loads(args.examples.read_text())
        seen=[literal(row) for row in recorded]
        insist(len(set(seen))==len(seen)==5 and set(seen)==all_patterns,'gluing or witness omission')
        print('710 heavy marked links, 5 joint forced graphs, weights',dict(Counter(int(x[1]) for x in seen)))
if __name__=='__main__':main()
