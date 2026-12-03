"""Propagate only required first roots, and use exact checkers for every output."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
import importlib.util
import json
from pathlib import Path


HERE = Path(__file__).parent
TAIL_GENERATOR = HERE.parent / 'finite-two-cycle-prefix/generate.py'
DYADIC_GENERATOR = HERE.parents[1] / 'finite-prefix/dyadic-windows/generate.py'
WIDTHS = (8, 12, 16, 24, 32, 48, 64, 80, 96, 128, 160, 224, 256)


def always_load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def lower_cap(n, e):
    m = (16*(Q(n,e)-Q(3*e,n))*10**9/Q(693147180)).__ceil__()
    # This is less than 2^(-m/16), hence less than the true phase modulus.
    q = (m+15)//16+10
    t = 1 << (16*q-m)
    lo, hi = 0, 1 << q
    while lo + 1 < hi:
        mid = (lo+hi)//2
        if mid**16 < t:
            lo = mid
        else:
            hi = mid
    assert 0 < lo and lo**16 * (1<<m) < 1<<(16*q)
    return Q(lo,1<<q)


def emit(k, wanted, tail_check):
    dyadic = always_load("stock_dyadic", DYADIC_GENERATOR)
    rows = dyadic.insertion_rows(k,max(wanted)+1)
    last_root = max(wanted.values())-1
    brackets = []
    widths = Counter()
    failures = []
    results = []
    for n in range(3,max(wanted)+1):
        P,Qn = list(rows[n]),list(rows[n+1])
        if len(brackets)!=min(last_root,(n-2)//2):
            raise ValueError((k,n,'invalid count',len(brackets)))
        checked = []
        successor = []
        previous = Q(0)
        for i,(lo,hi) in enumerate(brackets):
            sign = (-1)**i
            lo,hi = dyadic.refine(P,Qn,lo,hi,sign,n)
            if not previous<lo<hi<1:
                raise ValueError((k,n,i,'not ordered'))
            successor.append((previous,lo))
            previous=hi
            if n not in wanted or i>=wanted[n]-1:
                continue
            a,b=dyadic.shorten(P,Qn,lo,hi,sign)
            cap=lower_cap(n,wanted[n])
            if b>=cap:
                try:
                    a,b=dyadic.shorten(P,Qn,lo,min(hi,cap),sign)
                except ArithmeticError:
                    failures.append((k,n,i,'cap'))
                    continue
            for width in WIDTHS:
                if width>len(P):
                    widths['full']+=1
                    width=0
                    interval=False
                    break
                if (tail_check(n,P[:width],a,a,sign) and tail_check(n,P[:width],b,b,-sign)
                        and tail_check(n+1,Qn[:width],a,a,-sign)
                        and tail_check(n+1,Qn[:width],b,b,-sign)):
                    interval=tail_check(n+1,Qn[:width],a,b,-sign)
                    widths[width]+=1
                    break
            else:
                width=0
                interval=False
                widths['full']+=1
            ep=lambda t: (t.numerator,t.denominator.bit_length()-1)
            checked.append((i,*ep(a),*ep(b),width,interval))
            if not (dyadic.exact_sign(P,a)==sign and dyadic.exact_sign(P,b)==-sign
                    and dyadic.exact_sign(Qn,a)==-sign and dyadic.exact_sign(Qn,b)==-sign
                    and a<b<cap):
                raise ValueError((k,n,i,'full sign or cap mismatch'))
        if n in wanted:
            results.append((k,n,wanted[n],checked))
        if n%2 and len(successor)<last_root:
            successor.append((previous,Q(1)))
        brackets=successor
    return results,widths,failures


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('plan',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--cutoff',type=int,action='append')
    parser.add_argument('--size',type=int,action='append')
    args=parser.parse_args()
    lookup=defaultdict(dict)
    for k,n,e,*_ in json.loads(args.plan.read_text()):
        if ((args.cutoff is None or k in args.cutoff) and (args.size is None or n in args.size)):
            if not 0 < e or 7*e > n:
                raise ValueError((k,n,e))
            lookup[k][n]=e
    result=[]
    widths=Counter()
    fails=[]
    check=always_load('two_cycle_generate',TAIL_GENERATOR).test
    for k,wanted in sorted(lookup.items()):
        r,w,f=emit(k,wanted,check)
        result+=r
        widths.update(w)
        fails+=f
        print(k,len(r),dict(w),len(f),flush=True)
    if not result or fails:
        raise ValueError(('incomplete phase prefix',len(result),len(fails),fails[:20]))
    raw=json.dumps(result,separators=(',',':'))+'\n'
    args.output.write_text(raw)
    print('pairs',len(result),'widths',dict(widths),'failures',fails[:20],len(fails),'sha256',sha256(raw.encode()).hexdigest(),flush=True)


if __name__=='__main__':
    main()
