"""Independently replay the geometry and scalar margins of the projection tree."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import ceil, factorial, floor, isqrt
from hashlib import sha256
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
TOPIC = HERE.parent
DEFAULT_OCCUPATION = TOPIC / 'marked-regular-cutoff/review_occupancy.py'
sys.path.insert(0, str(TOPIC/'aspect-20/middle/two-circles'))
from check_rational import heights  # Existing audited coefficient envelope only.

G = 1 << 16
S = 1 << 64
ACTUAL_LO, ACTUAL_HI = Q(157,50), Q(22,7)
AMP_LO, AMP_HI = Q(314159,100000), Q(314160,100000)
SLABS = json.loads((TOPIC/'sine-projection/occupation-slabs.json').read_text())
BANDS = ((10,1143,91,104),(11,1415,84,118),(12,1728,77,133))


def taylor(x, degree):
    return sum((x**j/factorial(j) for j in range(degree+1)),Q(0))


def upper_sqrt(x, scale):
    y=scale*scale*x
    low=isqrt(floor(y))
    return Q(low+(low*low<y),scale)


@lru_cache(None)
def certified_vector(h, H):
    return heights(h,H)


def amplitude(a,b,h,H,N,x):
    upper=Q(H,2)
    r, coeffs = certified_vector(h,H)
    assert r == upper_sqrt(upper*upper+AMP_HI**2,S)
    rho=upper_sqrt((upper*upper+AMP_LO**2)/(upper*upper+9*AMP_LO**2),S)
    A=1+Q(3,a)
    R=S
    whole=Q(0)
    for j in range(1,b):
        R=ceil(R*A)
        whole+=Q(coeffs[j],S)*(1+Q(R,S))
    if A*rho<1:
        Hn=sum(Q(1,j) for j in range(2,b))
        nearest=Q(193,10)+Hn+min(Hn,r/(2*AMP_LO))
        tail=(r/AMP_LO)**2*(A*A/(1-A*rho)+1/(1-rho))/4
        linear=A*Q(coeffs[1],S)
        whole=min(whole,nearest+tail+linear)
    isolated=(upper*upper+9*AMP_LO**2)/(upper*upper+AMP_LO**2) > (1+Q(4,a))**2
    gain=Q(3) if isolated else Q(14,5)
    prefix=max(2*r*r/AMP_LO,b*r/AMP_LO) if isolated else max(2*r*r/AMP_LO,Q(100,3)*b*r/AMP_LO,(r/AMP_LO)**3)
    ex=taylor(Q(1,8),12)
    tick=0
    while ex**tick<prefix:
        tick+=1
    min_n=max(N,1+(Q(h,2)/AMP_HI)**2)
    penalty=max(min_n*gain/(b+gain/2),x*a*gain/(a+gain/2))
    return Q(tick,8)+whole-penalty


def ratios(a,b,h,H,N,x):
    lo,hi=Q(h//2),Q((H+1)//2)
    A=1+Q(3,a)
    sup=(A*A-1)*(1+(hi/ACTUAL_LO)**2)
    d=1/lo+Q(2,5)/Q(isqrt(16*(a-1)),4)
    decay=lo/2-Q(7,10)*(b-1)
    if decay>0:
        d=min(d,1/(taylor(decay,10)-1))
    n_effective=max(N,x*a,1+(lo/ACTUAL_HI)**2)
    for p in (3,5,7,9):
        if (p*p-1)>sup:
            continue
        q=min(1+(p*ACTUAL_HI/lo)**2,A*A*(1+(ACTUAL_HI/lo)**2))
        g=Q(p*p-1)*ACTUAL_LO**2/(ACTUAL_LO**2+hi*hi)
        sl=n_effective*g/(2+g)-(p-1)*ACTUAL_HI*d*q**(b//2)
        assert sl>0
        yield p,1/taylor(sl,16)


def inspect(node,x,region,tally):
    n,N,a,b,h,H=region
    low=max(n,x*a)
    top=min(N,(x+1)*b-1)
    if 'split' in node:
        assert low<=top and len(node['children'])==2
        j=node['at']
        if node['split']=='cutoff':
            assert a<=j<b
            children=((low,top,a,j,h,H),(low,top,j+1,b,h,H))
        elif node['split']=='height':
            assert h<j<H
            children=((low,top,a,b,h,j),(low,top,a,b,j,H))
        else:
            assert node['split']=='size' and low<=j<top
            children=((low,j,a,b,h,H),(j+1,top,a,b,h,H))
        for child,bounds in zip(node['children'],children,strict=True):
            inspect(child,x,bounds,tally)
        return
    assert node['bounds']==dict(zip(('first','last','k_lo','k_hi','s2_lo','s2_hi'),region))
    case=node['case']
    tally[case]+=1
    if case=='empty_size':
        assert low>top
        return
    assert low<=top
    if case=='empty_phase':
        assert Q(h*h,4)>(top-1)*ACTUAL_HI**2
    elif case=='before_middle':
        r=node['rank_floor']-1
        assert 400*r*r<=49*low and h*(r+1)>2*top
    elif case=='occupation':
        cert=SLABS[node['slab']]
        assert Q(cert['lower_aspect'])==x and Q(cert['upper_aspect'])==x+1
        assert cert['min_cutoff']<=a<=b<=cert['max_cutoff']
        S2=1/(1+(Q(H,2)/ACTUAL_LO)**2)
        assert low*S2>=Q(cert['load_floor']) and a*a*S2>=Q(cert['k_sin_floor'])**2
    else:
        assert case=='fourier' and h>=10
        margin,cap,z=(Q(node[k]) for k in ('margin','cap','phase'))
        assert 0<margin<-amplitude(a,b,h,H,low,x)
        assert cap>=1/taylor(margin,16)
        gamma=2/Q(5)*4/isqrt(16*(a-1))+2/Q(h)
        assert z>=2*ACTUAL_HI/h+ACTUAL_HI*gamma*(1+(2*ACTUAL_HI/h)**2)**(b//2)
        assert cap*G==int(cap*G) and z*G==int(z*G) and margin*G==int(margin*G)
        c=1-z*z/2
        assert c>0
        D=list(ratios(a,b,h,H,low,x))
        old=cap+sum(u for _,u in D)
        nxt=2*cap+sum(p*u for p,u in D)
        diff=c*c-old*old-nxt*nxt
        assert diff>0 and floor(diff*10**6)==node['slack_millionths']
        if 'min' not in tally or tally['min']>node['slack_millionths']:
            tally['min']=node['slack_millionths']


def occupation(source):
    bound = runpy.run_path(str(source))['bound']
    for key,row in SLABS.items():
        val=bound(Q(row['lower_aspect']),Q(row['upper_aspect']),row['min_cutoff'],row['max_cutoff'],row['min_k_sin'],Q(row['k_sin_floor']))
        assert floor(10**6*val)>=row['margin_floor_millionths']>0
        print(key,'independent margin',floor(10**6*val))


def audit(trees, occupation_review):
    occupation(occupation_review)
    harmonics=[]
    for k in range(77,134):
        A,q=1+Q(3,k),1-Q(1,k)
        c=q**k+sum((A**j-q**j)/j for j in range(2,k))
        assert c<=Q(183,20)
        harmonics.append(c)
    print('Harmonic loss ceiling in millionths',ceil(max(harmonics)*10**6))
    count=0
    for x,N,a,b in BANDS:
        B=1+isqrt(floor((N-1)*ACTUAL_HI**2))
        assert (N-1)*ACTUAL_HI**2<B*B
        size=sum(max(0,min(N,(x+1)*k-1)-max(1000,x*k)+1) for k in range(a,b+1))
        count+=size
        tally=Counter()
        source = (trees / f'aspect-{x}.json').read_bytes()
        inspect(json.loads(source),x,(1000,N,a,b,0,2*B),tally)
        print(x, size, dict(tally), 'SHA-256', sha256(source).hexdigest())
    assert count==9854
    print('Raw pairs',count)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--trees', type=Path, help='read certificate trees emitted by check_boxes.py')
    parser.add_argument('--occupation-review', type=Path, default=DEFAULT_OCCUPATION,
                        help='path to the independent occupation arithmetic checker')
    args = parser.parse_args()
    if args.trees is not None:
        audit(args.trees, args.occupation_review)
    else:
        with TemporaryDirectory() as out:
            subprocess.run([sys.executable, '-B', str(HERE/'check_boxes.py'), '--output', out], check=True)
            audit(Path(out), args.occupation_review)


if __name__=='__main__':
    main()
