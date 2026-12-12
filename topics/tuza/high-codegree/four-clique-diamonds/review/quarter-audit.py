"""Enumerate all nonempty subsets of requesting spokes in the 54 surviving ordinary links."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import argparse
import json


def audit(path):
    counts=Counter()
    tested=0
    for ln in path.read_text().splitlines():
        code,stage,_=json.loads(ln)
        if stage!='NO':continue
        n=ord(code[0])-63
        bits=''.join(format(ord(k)-63,'06b') for k in code[1:])
        E={e for e,b in zip(((u,v) for v in range(n) for u in range(v)),bits) if b=='1'}
        T={t for t in combinations(range(n),3) if set(combinations(t,2))<=E}
        roles=[u for u in range(n) if sum(u in t for t in T)==5]
        best=Fraction(10)
        for k in range(1,len(roles)+1):
            for S in combinations(roles,k):
                tested+=1
                f=Fraction(sum(not set(S).isdisjoint(t) for t in T),k)
                best=min(f,best)
        counts[best]+=1
    if min(counts)!=Fraction(7,4) or sum(counts.values())!=54:
        raise ValueError('unexpected local ratios')
    print(tested,'subsets;',dict((str(k),v) for k,v in sorted(counts.items())))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('inputs',type=Path,help='84-row non-tight-witnesses.jsonl')
    audit(p.parse_args().inputs)
