"""Verify disjoint and exhaustive coverage of one pinned Nanoda declaration table."""
from pathlib import Path
import sys, hashlib, json

def check(base, count=16):
    expected='55aee3352a8f8d61ac21ea9904a9485731b4bb7cd7fdec65a3be7a980ab774de'
    n=572831
    orders=set()
    records=[]
    for lane in range(count):
        d=base/f'lane-{lane}'
        if (d/'export.sha256').read_text().split()[0]!=expected:
            raise ValueError('Wrong export')
        orders.add((d/'order.sha256').read_text().split()[0])
        data=(d/'checked.txt').read_bytes()
        indices=list(map(int,data.splitlines()))
        if indices!=list(range(lane,n,count)):
            raise ValueError(f'Missing or duplicated check in lane {lane}')
        records.append(dict(lane=lane,total=len(indices),sha256=hashlib.sha256(data).hexdigest()))
    if len(orders)!=1 or sum(r['total'] for r in records)!=n:
        raise ValueError('Inconsistent declaration tables')
    return dict(export_sha256=expected,declarations=n,order_sha256=orders.pop(),lanes=records)

if __name__=='__main__':
    print(json.dumps(check(Path(sys.argv[1])),indent=2))
