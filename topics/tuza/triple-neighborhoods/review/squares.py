"""Transport the three witness lists to all labelled three- and four-page wheels."""
from collections import Counter
from itertools import combinations, product
import argparse
import json
from pathlib import Path


RIM = (1, 2, 3, 4)
TRIPLE = (9, 10, 11)


def edge(a,b):
    return (a,b) if a<b else (b,a)


def shell(labels):
    graph = {edge(0,u) for u in RIM}
    for i,u in enumerate(RIM):
        v = RIM[(i+1)%4]
        graph.add(edge(u,v))
        if labels[i] is not None:
            graph.update((edge(u,labels[i]), edge(v,labels[i])))
    vertices = {x for e in graph for x in e}
    graph.update(edge(v,b) for b in TRIPLE for v in vertices)
    return graph


def third_vertices(graph):
    adj = {}
    for a,b in graph:
        adj.setdefault(a,set()).add(b)
        adj.setdefault(b,set()).add(a)
    return {e: adj[e[0]] & adj[e[1]] for e in graph}


def transfer(certificate, image, graph, pages):
    packing = []
    used = set()
    for triangle in certificate['packing']:
        t = tuple(image[v] for v in triangle)
        assert len(t) == len(set(t)) == 3
        sides = {edge(a,b) for a,b in combinations(t,2)}
        assert sides <= graph and sides.isdisjoint(used)
        used |= sides
        packing.append(t)
    selection = {edge(image[a],image[b]) for a,b in certificate['cover']}
    assert selection <= graph and len(selection) <= 2*len(packing)
    marked = used-selection
    assert marked
    for a,b in marked:
        witnesses = pages[a,b]
        assert len(witnesses) == 5
        for c in witnesses:
            assert selection.intersection((edge(a,b), edge(a,c), edge(b,c)))
    return len(packing),len(selection),len(marked)


def one_wheel(certs, labels, path_start, step):
    graph = shell(labels)
    pages = third_vertices(graph)
    path = [RIM[(path_start+i*step)%4] for i in range(4)]
    def page_on(a,b):
        i = next(i for i,r in enumerate(RIM) if {r,RIM[(i+1)%4]}=={a,b})
        return labels[i]
    fresh = [page_on(a,b) for a,b in zip(path,path[1:])]
    assert None not in fresh
    if fresh[0] == fresh[2] and fresh[0] != fresh[1]:
        m = edge(path[1],path[2])
        assert {0,*TRIPLE,fresh[0],fresh[1]} <= pages[m]
        return 'overbook',None
    if max(map(len,pages.values()))>5:
        # Any fourth prescribed page is included in the graph, even when
        # the chosen three pages alone give a valid canonical packing.
        return 'overbook',None
    if len(set(fresh))==1:
        kind='aaa'
    elif len(set(fresh))==3:
        kind='abc'
    else:
        kind='aab'
        if fresh[1]==fresh[2]:
            path.reverse()
            fresh.reverse()
        assert fresh[0]==fresh[1] and fresh[1]!=fresh[2]
    mapping = {v:v for v in (0,*TRIPLE)}
    mapping.update(zip((2,3,4,1),path))
    mapping.update(zip(range(5,8),dict.fromkeys(fresh)))
    return kind,transfer(certs[kind],mapping,graph,pages)


def audit(path):
    certs=json.loads(path.read_text());assert set(certs)=={'aaa','aab','abc'}
    out={};witnesses={}
    for size in (3,4):
        distributions=Counter();wheels=Counter()
        for labels in product((None,5,6,7,8),repeat=4):
            if sum(x is not None for x in labels) != size:continue
            outcomes=[]
            for start in range(4):
                for step in (1,-1):
                    segments = [(start+i*step-(step<0))%4 for i in range(3)]
                    if any(labels[j] is None for j in segments):continue
                    kind,counts=one_wheel(certs,labels,start,step)
                    outcomes.append(kind);distributions[kind]+=1
                    if counts:assert witnesses.setdefault(kind,counts)==counts
            assert len(outcomes)==(2 if size==3 else 8)
            all_bad=all(i=='overbook' for i in outcomes)
            assert all_bad or all(i!='overbook' for i in outcomes)
            wheels['impossible' if all_bad else 'certified']+=1
        out[str(size)]=dict(wheels=dict(wheels),path_tests=dict(distributions))
    return dict(witnesses=witnesses,labelled_tests=out)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('certificates',nargs='?',type=Path,default=Path(__file__).resolve().parents[1]/'certificates.json')
    p.add_argument('--record',type=Path);a=p.parse_args()
    if not __debug__:p.error('enable Python assertions')
    report=audit(a.certificates);print(json.dumps(report,sort_keys=True))
    if a.record:a.record.write_text(json.dumps(report,indent=2)+'\n')
