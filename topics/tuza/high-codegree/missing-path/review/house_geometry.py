"""Reconstruct house sites and the marked triangles directly from graph edges."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations


def boundary(vertices):
    return frozenset(combinations(sorted(vertices), 2))


def neighbors(graph, v):
    return {a if b == v else b for a,b in graph if v in (a,b)}


path = {(2,3), (3,4), (4,5), (5,6)}
core = boundary(range(7)) - path
pe = tuple(combinations(range(5), 2))


def graph(pair):
    base = set(core)
    for c, row in enumerate(pair):
        mask, *columns = row
        slot = lambda j: 7 + 5 * c + j
        private = {(slot(a),slot(b)) for i,(a,b) in enumerate(pe) if mask >> i & 1}
        contacts = {(t,slot(j)) for t, flags in enumerate(columns,2) for j in range(5) if flags >> j & 1}
        actual = {v for e in private for v in e} | {b for _,b in contacts}
        base |= private | contacts | {(c,v) for v in actual}
    return frozenset(base)


def reason(subgraph):
    adjacency = {v: neighbors(subgraph,v) for edge in subgraph for v in edge}
    if any(len(a)>11 for a in adjacency.values()):return 'degree'
    common = {e: adjacency[e[0]] & adjacency[e[1]] for e in subgraph}
    if any(len(c)>5 for c in common.values()):return 'book'
    five=[(c,boundary(c)&subgraph) for c in common.values() if len(c)==5]
    if any(len(inside)>6 for _,inside in five):return 'seven_edges'
    for c,inside in five:
        if len(inside)==6 and sorted(sum(v in e for e in inside) for v in c)!=[2,2,2,3,3]:
            return 'six_edge_degree'
    for (a,b), common_edge in common.items():
        for d in common_edge:
            if b<d and any(len(boundary(four)&subgraph)>=2 for four in combinations(common_edge&adjacency[d],4)):
                return 'triangle'
    return None


class Chamber:
    def __init__(self, pair, pivot, k):
        base=graph(pair)
        assert pivot in range(2,7) and len(neighbors(base,pivot)) == 8
        old = neighbors(base,pivot)
        self.fresh=tuple(range(17,17+k))
        self.link = old | set(self.fresh)
        self.base = base | {(pivot,z) for z in self.fresh}
        decided = set().union(*(boundary({c}|neighbors(base,c)) for c in (0,1)))
        decided |= {(c,z) for c in (0,1) for z in self.fresh}
        # The two original closed neighborhoods determine every internal edge
        # within either. All undecided pairs lie in the third center's link.
        self.options = sorted(boundary(self.link)-decided-self.base)
        self.bit = {e:1<<i for i,e in enumerate(self.options)}
        self.upper = self.base | set(self.options)
        self.stars = {0,1,pivot}
        self.rims = {}
        for edge in self.base:
            if not self.stars.intersection(edge):continue
            a,b=edge
            self.rims[edge] = [boundary((a,b,w)) for w in neighbors(self.upper,a)&neighbors(self.upper,b)]
        self.maps=[]
        for order in permutations(self.fresh):
            fresh_image=dict(zip(self.fresh,order))
            def image(e):return tuple(sorted(fresh_image.get(v,v) for v in e))
            assert {image(e) for e in self.base}==self.base
            self.maps.append([self.bit[image(e)] for e in self.options])

    def mask(self, es):
        return sum(self.bit[e] for e in es-self.base)

    def check(self,w):
        if w[0]=='excluded':
            listed={tuple(x) for x in w[1]}
            assert all(len(e)==2 and e[0]<e[1] for e in listed) and listed <= self.upper
            why=reason(listed);assert why
            return (self.mask(listed),0),why,0
        tag,triangles,selected,extras=w
        assert tag=='packing' and triangles
        chosen={tuple(e) for e in selected};assert chosen<=self.upper and len(chosen)<=2*len(triangles)
        used=set()
        for tri in triangles:
            assert len(tri)==3 and len(set(tri))==3
            es=boundary(tri);assert es<=self.upper and es.isdisjoint(used)
            used.update(es)
        marks=used-chosen; assert marks
        require=used|chosen; forbid=set()
        extra={tuple(e): ts for e,ts in extras}
        outside={e for e in marks if e not in self.rims}
        assert outside==extra.keys() and len(extra)==len(extras)
        for a,b in outside:
            thirds=set()
            for tri in extra[a,b]:
                assert len(tri)==3 and len(set(tri))==3
                t=boundary(tri);assert (a,b) in t and t<=self.upper and t&chosen
                thirds.update(set(tri)-{a,b});require.update(t)
            assert len(thirds)==len(extra[a,b])==5
        for mark in marks-outside:
            for tri in self.rims[mark]:
                if not tri & chosen:
                    undecided=tri-self.base
                    assert len(undecided)==1
                    forbid.update(undecided)
        assert require.isdisjoint(forbid)
        return (self.mask(require),self.mask(forbid)), 'packing', len(outside)

    def orbit(self, clause):
        result=set()
        for m in self.maps:
            def convert(s):
                val=0
                while s:
                    bit=s&-s;val |= m[bit.bit_length()-1];s ^= bit
                return val
            result.add(tuple(map(convert,clause)))
        return result

    def degrees(self):
        return [(len(neighbors(self.base,v)&self.link),sum(m for e,m in self.bit.items() if v in e)) for v in sorted(self.link)]
