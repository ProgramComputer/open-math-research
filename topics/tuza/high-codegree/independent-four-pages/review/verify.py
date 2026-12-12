"""Independent finite replay of the single-tip-edge product certificate."""
import argparse
from array import array
from collections import Counter
from itertools import combinations,product
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent

def require(test,message):
    if not test:
        raise ValueError(message)

def parse(data):
    basis=[list(map(int,l.split())) for l in (data/'basis.tsv').read_text().splitlines()]
    groups=[list(map(int,l.split())) for l in (data/'group-defs').read_text().splitlines()]
    boxes=[]
    for l in (data/'box-certs').read_text().splitlines():
        a,b,c,op,k=l.split()
        boxes.append([[int(a),int(b),int(c)],op,int(k)])
    ids={q[-1] for q in boxes}
    return {'rules':{str(i):basis[i] for i in sorted(ids)},'groups':groups,'boxes':boxes}

def check_rule(raw):
    cost,x,packed,*keys=raw
    require(len(keys)==3,'a rule needs three coordinates')
    if (x,packed)==(-1,-1):
        coord=keys[0]-256
        require(0<=coord<5 and keys==[256+coord]*3 and cost==[8,8,9,9,3][coord],'invalid resource exclusion')
        return
    edges=[p for p in combinations(range(7),2) if p[0]<3 or p==(3,4)]
    triangles=[]
    for vs in combinations(range(7),3):
        ee=list(combinations(vs,2))
        if all(e in edges for e in ee):
            triangles.append(sum(1<<edges.index(e) for e in ee))
    require(0<=x<1<<len(edges) and 0<=packed<1<<len(edges) and (x or packed),'bad core mask')
    # Reconstruct an actual disjoint family from its edge union.
    possible={0}
    for t in triangles:
        if t & ~packed:continue
        possible.update({p|t for p in possible if not p&t})
    require(packed in possible,'packed edge union has no triangle partition')
    require(cost==x.bit_count()-2*(packed.bit_count()//3),'wrong core deficit')
    require(not (packed&~x&(1<<edges.index((3,4)))),'unselected packed rim')
    protected=0
    for t in triangles:
        if not t&x:
            require(not packed&t,'uncovered core triangle uses a packed edge')
            protected|=t
    for c,idx in enumerate(keys):
        spokes=[1<<edges.index((c,t)) for t in range(3,7)]
        b=sum(1<<j for j,s in enumerate(spokes) if s&(packed|protected))
        f=sum(1<<j for j,s in enumerate(spokes) if s&x)
        require(idx==16*b+f,'incorrect occupied/protected or selected spokes')


def boxes(data,path):
    used={int(i):s for i,s in data['rules'].items()}
    for rule in used.values():check_rule(rule)
    source=path.read_bytes();require(len(source)==261*227638,'truncated profile domain')
    coordinates={k for t in used.values() for k in t[3:]}|{k for i,p,k,v in data['groups']}
    cols={k:array('b',source[k::261]) for k in coordinates}
    del source
    members={0:range(227638)};child={}
    for i,p,k,v in data['groups']:
        key=(p,k,v)
        require(i not in members and p in members and key not in child,'invalid group definition')
        selected=array('I',(j for j in members[p] if cols[k][j]==v))
        require(0<len(selected)<len(members[p]),'empty or nonproper group')
        members[i]=selected
        child[key]=i
    rules={tuple(g):(op,k) for g,op,k in data['boxes']}
    require(len(rules)==len(data['boxes']),'multiple rules for one box')
    values={}
    def levels(g,k):
        if (g,k) not in values:values[g,k]=tuple(sorted({cols[k][j] for j in members[g]}))
        return values[g,k]
    done={};visiting=set();paths=Counter()
    def prove(g):
        if g in done:return done[g]
        require(g in rules and g not in visiting,'unproved box or cycle')
        visiting.add(g)
        op,k=rules[g];base,*_=used[k];indices=used[k][3:]
        coords=[levels(gr,j) for gr,j in zip(g,indices)]
        failed=[vals for vals in product(*coords) if base+sum(vals)>0]
        if op=='L':require(not failed,'leaf has an uncovered tuple')
        else:require(op=='S' and failed,'invalid split')
        depth=0
        for vals in failed:
            sub=tuple(sorted(gr if len(lv)==1 else child[gr,j,val] for gr,j,val,lv in zip(g,indices,vals,coords)))
            require(len(members[sub[0]])*len(members[sub[1]])*len(members[sub[2]])<len(members[g[0]])*len(members[g[1]])*len(members[g[2]]),'failure is not a proper subbox')
            depth=max(depth,1+prove(sub))
        paths[op]+=1;visiting.remove(g);done[g]=depth
        return depth
    depth=prove((0,0,0))
    require(set(done)==set(rules) and len(done)==65 and paths['L']==36 and depth==6,'different decision tree')
    print(len(used),'verified rules;',len(coordinates),'coordinates;',len(members),'profile groups;',len(done),'boxes,',paths['L'],'leaves; maximum depth',depth)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--records',type=Path,help='original basis.tsv, group-defs, and box-certs directory')
    parser.add_argument('--cxx',default='c++')
    parser.add_argument('--profiles',type=Path,help='use a full-profile census already regenerated by this verifier')
    parser.add_argument('--save-profiles',type=Path)
    args=parser.parse_args()
    cert=parse(args.records) if args.records else json.loads((HERE/'certificate.json').read_text())
    if args.profiles:
        boxes(cert,args.profiles)
        return
    with TemporaryDirectory() as td:
        binary=Path(td)/'census';profiles=args.save_profiles or Path(td)/'profiles'
        subprocess.run([args.cxx,'-O3','-std=c++20',HERE/'census.cpp','-o',binary],check=True)
        subprocess.run([binary,profiles],check=True)
        boxes(cert,profiles)
if __name__=='__main__':main()
