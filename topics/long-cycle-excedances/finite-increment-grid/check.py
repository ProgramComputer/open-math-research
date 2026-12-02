"""Check the binomial grids on the first row of each constant-rank block."""
from collections import defaultdict
from itertools import groupby
import json
from math import comb, isqrt
from pathlib import Path


def central_rank(n):
    return isqrt(49*n)//20


def global_peak(n, p):
    # The coefficient at d counts all mesh samples after clearing p**n.
    grid = [comb(n, d) * sum(j**d * (p-j)**(n-d) for j in range(1, p))
            for d in range(n+1)]
    peak = max(grid)
    return grid.index(peak), peak


def verify(n, p, q, peak, upper_hundredths):
    den = q**n - 2*n*q*(q-1)**n
    assert den > 0
    common = p**n * den
    upper = (peak + 2*n*p*(p-1)**n) * q**(n+1)
    loss = 2*(n+1)*(p-1)**(n+1) * q**(n+1)
    assert 100*upper < upper_hundredths*common
    assert 1000*loss < common
    return dict(q=q, upper_billionths=(10**9*upper+common-1)//common,
                loss_billionths=(10**9*loss+common-1)//common)


def main():
    results = []
    covered = defaultdict(int)
    for p in range(1, isqrt(999)//2+1):
        for h, sizes in groupby(range(max(251,4*p*p), 1000), central_rank):
            ns = list(sizes)
            n = ns[0]
            d, peak = global_peak(n,p)
            row = dict(first=n,last=ns[-1],p=p,h=h,peak_degree=d,peak=str(peak))
            row['near'] = verify(n,p,h+1,peak,67)
            if p<=h:
                row['center'] = verify(n,p,h,peak,57)
            results.append(row)
            covered['size_rank_pairs'] += len(ns)
            covered['size_rank_cutoff_triples'] += sum(m//2-7 for m in ns)
    assert len(results)==84 and sum('center' in row for row in results)==56
    assert covered==dict(size_rank_pairs=8843,size_rank_cutoff_triples=2878880)
    print(dict(covered),len(results),'blocks')
    for label in ('near','center'):
        maximum=max(row[label]['upper_billionths'] for row in results if label in row)
        print(label,'upper bound in billionths',maximum)
    text=json.dumps(results,indent=2)+'\n'
    target=Path(__file__).with_name('endpoints.json')
    if target.exists():
        assert target.read_text()==text
    else:
        target.write_text(text)


if __name__=='__main__':
    main()
