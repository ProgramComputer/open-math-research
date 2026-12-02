"""Exact binomial-grid increment budgets. Usage: python check_full_grid.py record.jsonl."""
from math import isqrt
from pathlib import Path
import json
import sys
from flint import fmpz_poly


def run(out):
    records = 0
    pairs = 0
    best = {}
    failures = {}
    for p in range(1, 16):
        first = max(251, 4*p*p)
        linear = [fmpz_poly([p-j,j]) for j in range(1,p)]
        powers = [factor**first for factor in linear]
        for n in range(first, 1000):
            h = isqrt(49*n)//20
            grid = sum(powers, fmpz_poly())
            values = [int(grid[a]) for a in range(1, n)]
            peak = max(values)
            k = 2+values.index(peak)
            pairs += len(values)
            pm = p**n
            numerator = peak + 2*n*p*(p-1)**n
            row = dict(n=n,p=p,peak_k=k,peak=str(peak))
            for kind, q, cap in [('near',h+1,67),('center',h,57)]:
                if kind == 'center' and p>h:
                    continue
                den = q**n - 2*n*q*(q-1)**n
                assert den>0
                upper = numerator * q**(n+1)
                lower = 2*(n+1)*(p-1)**(n+1)*q**(n+1)
                base = pm * den
                if 100*upper>=cap*base or 1000*lower>=base:
                    failures[kind] = failures.get(kind,0)+1
                for side,num in [(kind,upper),(kind+'_loss',lower)]:
                    old=best.get(side)
                    if old is None or old[0]*base<num*old[1]:
                        best[side]=(num,base,(n,k,p,q))
                row[kind+'_1000000_upper']=(10**6*upper + base-1)//base
                row[kind+'_1000000_loss']=(10**6*lower+base-1)//base
            print(json.dumps(row,separators=(',',':')),file=out)
            records += 1
            powers = [power * factor for power,factor in zip(powers,linear)]
        print(f'p={p} complete',flush=True)
    print('row/rank pairs',records,'row/rank/cutoff triples',pairs,'failed budgets',failures)
    print({name:(x[2],(10**9*x[0]+x[1]-1)//x[1]) for name,x in best.items()})
    if failures:
        raise SystemExit(1)

if __name__=='__main__':
    with Path(sys.argv[1]).open('w') as out:
        run(out)
