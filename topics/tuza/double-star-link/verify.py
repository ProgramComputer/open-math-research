"""Positive WKE certificates for every small subquartic induced-double-star completion."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations,combinations_with_replacement
import json
from math import factorial
from pathlib import Path

BASE={(0,1),*( (0,v) for v in range(2,5)),*( (1,v) for v in range(5,8))}

def cover(edges,budget):
    """Find a vertex cover, branching on one vertex versus all its neighbors."""
    if not edges:return frozenset()
    if budget<=0:return None
    adj={}
    for a,b in edges:adj.setdefault(a,set()).add(b);adj.setdefault(b,set()).add(a)
    a=max(adj,key=lambda v:len(adj[v]))
    one=cover(tuple(e for e in edges if a not in e),budget-1)
    if one is not None:return one|{a}
    neighbors=adj[a]
    if len(neighbors)>budget:return None
    many=cover(tuple(e for e in edges if neighbors.isdisjoint(e)),budget-len(neighbors))
    return None if many is None else many|neighbors

def certificate(n,edges,k):
    adj=[0]*n
    for a,b in edges:adj[a]|=1<<b;adj[b]|=1<<a
    @lru_cache(None)
    def largest(mask):
        if not mask:return ()
        a=(mask&-mask).bit_length()-1;rest=mask^(1<<a)
        result=largest(rest)
        for b in range(n):
            if not rest&adj[a]&(1<<b):continue
            candidate=((min(a,b),max(a,b)),)+largest(rest^(1<<b))
            if len(candidate)>len(result):result=candidate
        return result
    matching=largest((1<<n)-1)
    obvious=frozenset([0,1,*range(8,8+k)])
    if len(obvious)<=len(matching):return obvious,matching,0
    q=cover(tuple(sorted(edges-set(matching))),len(matching))
    if q is not None:return q,matching,0
    def all_matchings(mask):
        if not mask:yield ();return
        a=(mask&-mask).bit_length()-1;rest=mask^(1<<a)
        yield from all_matchings(rest)
        for b in range(n):
            if not rest&adj[a]&(1<<b):continue
            for tail in all_matchings(rest^(1<<b)):
                yield ((min(a,b),max(a,b)),)+tail
    extra=0
    for matching in all_matchings((1<<n)-1):
        extra+=1
        q=cover(tuple(sorted(edges-set(matching))),len(matching))
        if q is not None:return q,matching,extra
    raise ValueError(('no WKE certificate',n,sorted(edges)))

def check(edges,q,matching):
    used=[v for edge in matching for v in edge]
    if (len(used)!=len(set(used)) or not set(matching)<=edges or len(q)>len(matching)
            or any(q.isdisjoint(edge) for edge in edges-set(matching))):
        raise ValueError('invalid WKE certificate')

def orbit_size(triple):
    result=factorial(3)
    for count in Counter(triple).values():result//=factorial(count)
    return result

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    digest=sha256();rows=[];total=0;labelled=0;fallback=0
    for k in range(1,4):
        admitted=0;labelled_k=0;considered=0
        triples=list(combinations_with_replacement(range(1,1<<k),3))
        for left in triples:
            for right in triples:
                contacts=left+right
                for internal in range(1<<(k*(k-1)//2)):
                    considered+=1;edges=set(BASE)
                    for i,mask in enumerate(contacts):
                        edges.update((2+i,8+w) for w in range(k) if mask>>w&1)
                    for bit,(a,b) in enumerate(combinations(range(k),2)):
                        if internal>>bit&1:edges.add((8+a,8+b))
                    degree=[sum(v in edge for edge in edges) for v in range(8+k)]
                    if min(degree)<2 or max(degree)>4:continue
                    q,matching,extra=certificate(8+k,edges,k)
                    check(edges,q,matching)
                    admitted+=1;fallback+=extra
                    labelled_k+=orbit_size(left)*orbit_size(right)
                    record=[k,list(contacts),internal,sorted(q),sorted(map(list,matching))]
                    digest.update((json.dumps(record,separators=(',',':'))+'\n').encode())
        rows.append(dict(extra_vertices=k,attachment_representatives=considered,
                         admissible_representatives=admitted,labelled_completions=labelled_k))
        total+=admitted;labelled+=labelled_k
    report=dict(rows=rows,wke_certificates=total,labelled_completions=labelled,
                invalid_certificates=0,fallback_matching_candidates=fallback,
                certificate_sha256=digest.hexdigest())
    text=json.dumps(report,indent=2)+'\n'
    if args.output:args.output.write_text(text)
    print(text,end='')

if __name__=='__main__':main()
