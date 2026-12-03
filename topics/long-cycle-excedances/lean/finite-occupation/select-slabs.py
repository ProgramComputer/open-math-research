"""Select broad scalar slabs, then certify each selected slab with exact rationals."""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
from pathlib import Path
import importlib.util
import json
import sys

HERE = Path(__file__).parent
OCC = HERE.parents[1] / 'marked-regular-cutoff'
sys.path.insert(0,str(OCC))
from occupancy_certificate import Slab, certify, SCALE

path=HERE/'scout-occupation.py'
spec=importlib.util.spec_from_file_location('scout',path)
scout=importlib.util.module_from_spec(spec)
spec.loader.exec_module(scout)


def sine(n,e,G=10**7):
    p,d=3141592*e,1000000*n
    return G*(5040*p*d**6-840*p**3*d**4+42*p**5*d**2-p**7)//(5040*d**7)


def first(n):
    return isqrt(49*n)//20+1


def select(records):
    options=defaultdict(set)
    for k,n,e,lo,hi,base,end,a,_ in records:
        options[(Q(lo).limit_denominator(4000),Q(hi).limit_denominator(4000),base,end,a)].add((k,n))
    shapes=defaultdict(set)
    for k,n,e,*_ in records:
        for stride in (5,10,20,80):
            base = max(13,k//stride*stride)
            end = min(83, max(base+stride-1,(k//stride+1)*stride-1))
            if n+1==3*k:
                shapes[(3-Q(1,base),Q(3),base,end)].add((k,n))
                continue
            for d in ((4,8) if n<4*k else (1,2)):
                i=n*d//k
                lo = max(Q(2)+Q(1,84), Q(i,d))
                shapes[(lo,Q(i+1,d),base,end)].add((k,n))
                if i*k==n*d and i>(3*d if n>=3*k else 2*d+1):
                    shapes[(Q(i-1,d),Q(i,d),base,end)].add((k,n))
    for i,((lo,hi,base,end),domain) in enumerate(sorted(shapes.items())):
        if len(domain)<4:
            continue
        l,h=0,min(20,end-1)
        while l<h:
            a=(l+h)//2
            m,load,angle=scout.cost(float(lo),float(hi),base,end,a)
            if m>0.0001: h=a
            else: l=a+1
        m,load,angle=scout.cost(float(lo),float(hi),base,end,l)
        if m<=0.0001:
            continue
        options[(lo,hi,base,end,l)].update(domain)
        if (i+1)%200==0:
            print('scanned',i+1,'scalar slab shapes',flush=True)
    feasible={}
    best={(k,n):e for k,n,e,*_ in records}
    for slab, domain in sorted(options.items()):
        lo,hi,base,end,a=slab
        load=max(Q(6,5),lo*a*a/end) if a else Q(6,5)
        angle=max(Q(a),Q(isqrt((SCALE**2*load*base/hi).__floor__()),SCALE))
        hits={}
        G=10**7
        for k,n in domain:
            assert base<=k<=end and lo*k<=n<=hi*k
            for e in range(first(n),min(best[k,n]+2,n//7)+1):
                v=sine(n,e,G)
                if v>0 and load*G*G<=n*v*v and angle*G<=k*v:
                    hits[k,n]=(e,v)
                    break
        if hits:
            feasible[slab]=hits
    remaining=set(best)
    selected=[]
    proofs=[]
    assignment={}
    while remaining:
        slab=max(feasible,key=lambda s: (
            len(feasible[s].keys()&remaining),
            -sum(max(0,feasible[s][kn][0]-best[kn]) for kn in feasible[s].keys()&remaining),
            s))
        keys=feasible[slab].keys()&remaining
        if not keys:
            raise ValueError(('uncovered pairs',len(remaining),sorted(remaining)[:12]))
        lo,hi,base,end,a=slab
        try:
            proof=certify(Slab(lo,hi,base,end,a))
        except AssertionError:
            del feasible[slab]
            continue
        index=len(selected)
        selected.append(slab)
        proofs.append({'region':'finite_small_occupation',**proof})
        for kn in keys:
            assignment[kn]=(*feasible[slab][kn],index)
        remaining-=keys
        if len(selected)%50==0:
            print('selected',len(selected),'remaining',len(remaining),flush=True)
    for slab in selected:
        i=selected.index(slab)
        for kn,(e,v) in feasible[slab].items():
            if (e,v,i)<assignment[kn]:
                assignment[kn]=(e,v,i)
    return proofs,assignment


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scout',type=Path)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    original=json.loads(args.scout.read_text())
    proofs,assignment=select(original)
    records=[[k,n,e,v,index] for (k,n),(e,v,index) in sorted(assignment.items())]
    windows=sum(e-1 for _,_,e,_,_ in records)
    saved=sum(n//2-e for _,n,e,_,_ in records)
    digest=lambda f:sha256(f.read_bytes()).hexdigest()
    rows=args.output/'phase-entrances.json'
    fixture=args.output/'slabs.json'
    rows.write_text('[\n'+',\n'.join('  '+json.dumps(row,separators=(',',':')) for row in records)+'\n]\n')
    fixture.write_text(json.dumps({'scale': SCALE,'slabs':proofs},indent=2)+'\n')
    print('slabs',len(proofs),'pairs',len(records),'windows remaining',windows,'purged',saved,'max rank',max(i[2] for i in records),flush=True)
    print('minimum exact margin in millionths',min(r['margin_floor_millionths'] for r in proofs),flush=True)
    print('roster digest',digest(rows),'fixture digest',digest(fixture),flush=True)
