"""Derive cubical conditions from exact K2,3 endpoint links and a third star."""
from collections import Counter
from itertools import combinations, permutations


def edges(vertices):
    return frozenset(combinations(sorted(vertices), 2))


def neighbors(graph, u):
    return {b if u == a else a for a, b in graph if u in (a, b)}


def fixed_graph(pair):
    graph = set(edges(range(7)) - edges((2,3,4)) - {(5,6)})
    positions = tuple(combinations(range(5),2))
    for center, (mask, *tips) in enumerate(pair):
        offset = 7 + 5*center
        used = set()
        for i, (a,b) in enumerate(positions):
            if mask >> i & 1:
                graph.add((offset+a,offset+b))
                used.update((a,b))
        for tip, bits in enumerate(tips, 2):
            for j in range(5):
                if bits >> j & 1:
                    graph.add((tip, offset+j))
                    used.add(j)
        graph.update((center,offset+j) for j in used)
    return frozenset(graph)


def exclusion(graph):
    adj = {u: neighbors(graph,u) for u in set().union(*graph)}
    if max(map(len,adj.values())) > 11:
        return 'degree'
    pages = {e: adj[e[0]] & adj[e[1]] for e in graph}
    if max(map(len,pages.values())) > 5:
        return 'book'
    incidences = Counter()
    for (a,b), common in pages.items():
        if len(common) != 5:
            continue
        inside = edges(common) & graph
        if len(inside) > 6:
            return 'dense'
        if len(inside) == 6:
            if sorted(sum(v in e for e in inside) for v in common) != [2,2,2,3,3]:
                return 'six_edge_shape'
            incidences.update((a,b))
    if any(n > 1 for n in incidences.values()):
        return 'matching'
    for (a,b), C in pages.items():
        for z in C:
            if z > b:
                q = C & adj[z]
                if len(q)>=4 and len(edges(q) & graph)>=2:
                    return 'triangle'
    raise ValueError('no obstruction in the supplied edges')


def literal(graph, packing, selection):
    selected = set(map(tuple, selection))
    assert len(selected)==len(selection) and selected <= graph and len(selected)<=2*len(packing)
    spent = set()
    for t in packing:
        tri = edges(t)
        assert len(t)==len(set(t))==3 and tri <= graph and not (tri & spent)
        spent.update(tri)
    marks = spent - selected
    assert marks
    return spent, selected, marks


class Chamber:
    def __init__(self, pair, pivot, count):
        graph = fixed_graph(pair)
        old = neighbors(graph,pivot)
        assert pivot in range(2,7) and len(old)==8 and {0,1} <= old and count in range(4)
        new = tuple(range(17,17+count))
        self.link = old | set(new)
        self.base = graph | {(pivot,w) for w in new}
        # The two induced closed neighborhoods fix positive and negative adjacencies.
        decided = set().union(*(edges({v} | neighbors(graph,v)) for v in (0,1)))
        decided.update((v,w) for v in (0,1) for w in new)
        self.options = sorted(edges(self.link)-decided-self.base)
        self.bit = {e: 1<<j for j,e in enumerate(self.options)}
        self.upper = self.base | self.bit.keys()
        self.star_pages = {}
        for e in self.base:
            if {0,1,pivot}.intersection(e):
                a,b = e
                self.star_pages[e] = [edges((a,b,w)) for w in
                                      neighbors(self.upper,a) & neighbors(self.upper,b)]
        self.maps = []
        for order in permutations(new):
            perm = dict(zip(new,order))
            def image(e):
                return tuple(sorted(perm.get(v,v) for v in e))
            assert {image(e) for e in self.base} == self.base
            self.maps.append([self.bit[image(e)] for e in self.options])

    def mask(self, subset):
        return sum(self.bit[e] for e in subset - self.base)

    def check(self, row):
        if row[0] == 'excluded':
            subset = set(map(tuple, row[1]))
            assert subset and subset <= self.upper
            return (self.mask(subset),0),exclusion(subset),0
        kind, packing, selection, claims = row
        assert kind == 'packing'
        spent,selected,marks = literal(self.upper,packing,selection)
        must = spent | selected
        forbid = set()
        external = {tuple(e): pages for e,pages in claims}
        offstar = marks - self.star_pages.keys()
        assert len(claims)==len(external) and external.keys()==offstar
        for a,b in offstar:
            thirds=set()
            for t in external[a,b]:
                tri=edges(t)
                assert len(t)==len(set(t))==3 and (a,b) in tri and tri<=self.upper and tri&selected
                thirds.update(set(t)-{a,b})
                must.update(tri)
            assert len(thirds)==len(external[a,b])==5
        for e in marks - offstar:
            for t in self.star_pages[e]:
                if t & selected:
                    continue
                pending=t-self.base
                assert len(pending)==1
                forbid.update(pending)
        assert not must & forbid
        return (self.mask(must), self.mask(forbid)), 'packing', len(offstar)

    def orbit(self, clause):
        def convert(maps, mask):
            image=0
            while mask:
                low=mask&-mask
                image |= maps[low.bit_length()-1]
                mask ^= low
            return image
        return {tuple(convert(maps,m) for m in clause) for maps in self.maps}

    def degrees(self):
        return [(len(neighbors(self.base,w)&self.link),
                 sum(bit for e,bit in self.bit.items() if w in e)) for w in sorted(self.link)]
