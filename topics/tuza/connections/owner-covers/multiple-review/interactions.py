"""Local tests of the packing changes in multiple.md, with no external packages."""
from collections import Counter
from functools import cache
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def edge(a, b):
    assert a != b
    return ''.join(sorted((a, b)))


def links(pairs):
    return {edge(a,b) for a,b in pairs}


@cache
def clique(names):
    return frozenset(links(combinations(names,2)))


@cache
def triples(names):
    return tuple(clique(''.join(t)) for t in combinations(names,3))


@cache
def packings(unit):
    return [F for chosen in combinations(triples(unit),len(unit)-3)
            if len(F := frozenset.union(*chosen)) == 3*(len(unit)-3)]


def names_for_tips(vertices, lists):
    """Choose a previous name or one fresh name for each tip.

    Each list consists of the incident base vertices, then an optional
    preceding index to distinguish the two ordinary tips of the same base.
    """
    def descend(pool, chosen):
        if len(chosen) == len(lists):
            yield pool,chosen
            return
        blocked, earlier = lists[len(chosen)]
        fresh = chr(65 + len(pool)-len(vertices))
        for tip in pool + fresh:
            if tip in blocked or (earlier is not None and tip == chosen[earlier]):
                continue
            yield from descend(pool+(fresh if tip == fresh else ''), chosen+tip)
    yield from descend(vertices,'')


class Layout:
    """Type 2 owner first letter is the apex. Every type 3 owner has one tip."""
    def __init__(self, heads, threes, connector, triangle):
        self.two = heads
        self.three = threes
        self.connector = connector
        self.triangle = triangle
        self.vertices = ''.join(sorted(set(''.join(heads+threes))))
        self.owners = [clique(o) for o in heads+threes]
        self.old = frozenset.union(*self.owners)
        assert len(self.old) == 3*len(self.owners)
        self.legs = [links((o[0]+o[1],o[0]+o[2])) for o in heads]
        # Earlier pair exclusions are used only for the later triples.
        self.forbidden = set(self.old)
        if triangle and not connector:
            for legs in self.legs:
                for leg in legs:
                    for other in self.legs + self.owners[len(heads):]:
                        if other is legs:
                            continue
                        for e in other:
                            if len(set(leg+e)) == 3:
                                self.forbidden |= {''.join(sorted(set(leg)^set(e)))}

    def legal(self, R):
        if R & self.forbidden:
            return False
        nb = {x:set() for x in set(self.pool) | set('12345')}
        for a,b in R:
            nb[a].add(b)
            nb[b].add(a)
        for legs in self.legs:
            if any(nb[a] & nb[b] for a,b in legs):
                return False
        for owner in self.three:
            if any(len(nb[a] & nb[b]) != 1 for a,b in clique(owner)):
                return False
        return True

    def instances(self):
        rows = [(o,None) for o in self.three]
        for o in self.two:
            rows.extend([(o,None),(o,len(rows))])
        for self.pool, self.tips in names_for_tips(self.vertices,rows):
            self.R, self.unused = set(),set()
            if self.connector:
                self.R.add(edge(*self.connector))
            for o,t in zip(self.three,self.tips):
                self.R |= {edge(t,x) for x in o}
            self.page_sets = []
            for i,o in enumerate(self.two):
                j = len(self.three)+2*i
                s,u = self.tips[j:j+2]
                pages = [(z,clique(o[1:]+z)) for z in (s,u)]
                for z,P in pages:
                    self.unused |= P-self.old
                    # A page side itself cannot be an owner edge.
                    self.R |= P-{edge(*o[1:])}
                self.page_sets.append(pages)
            if not self.legal(self.R):
                continue
            if any(face <= self.unused for face in triples(self.pool)):
                continue
            self.obvious_unit = False
            if len(self.two) == 2 and len(self.vertices) == 5:
                self.obvious_unit = clique(self.vertices) <= self.unused | self.old
            yield self

    def units(self, needs, count):
        # A changed unit contains a packed prescription. It can contain
        # arbitrary other marked names and anonymous vertices outside the
        # layout. Omitting outside incidences relaxes the constraints.
        for n in (4,5):
            for k in range(2,min(n,len(self.pool))+1):
                for subset in combinations(self.pool,k):
                    core = ''.join(subset)
                    if not (clique(core)&needs):
                        continue
                    unit = core + '12345'[:n-k]
                    C = clique(unit)
                    R = self.R | C
                    if not self.legal(R):
                        continue
                    faces = [T for T in triples(self.pool+unit[k:]) if T <= R]
                    external = set().union(*(T for T in faces if not T <= C))
                    for old in packings(unit):
                        if old & (external | self.unused) or not (old & needs):
                            continue
                        blank = C-old | self.unused
                        if any(face <= blank for face in faces):
                            continue
                        # No two ordinary tips on the same base can
                        # contribute unused sides to a common unit.
                        for group in self.page_sets:
                            assert sum(bool(P & C) for tip,P in group) <= 1
                        count['units'+str(n)] += 1
                        yield unit, old

    def insert(self, fixed, chosen):
        pages = [clique(t) for t in fixed] + [P for _,P in chosen]
        assert len(pages) == len(self.owners)+1
        full = frozenset.union(*pages)
        assert len(full) == 3*len(pages), (self.vertices,self.tips,pages)
        assert full <= self.old | self.R
        return full - self.old

    def two_leg_pair(self, kind, count):
        req = edge(*self.connector)
        choices = []
        for P,Q in product(*self.page_sets):
            s,u = P[0],Q[0]
            if kind == 'heads' and s == u:
                continue
            if kind == 'chain' and s == 'w':
                continue
            if kind == 'apices' and (s == 'd' or u == 'b'):
                continue
            if P[1] & Q[1]:
                assert kind == 'apices' and s == 'e' and u == 'c'
                continue
            used = self.insert([self.triangle],[P,Q])
            choices.append((s,u,used-{req}))
        if self.obvious_unit:
            count['excluded five-cliques'] += 1
            return
        # Bare connector, including the case when it is itself an
        # unused side of a page that was not chosen.
        if not any(T <= (self.unused|{req}) for T in triples(self.pool)):
            assert choices, (kind,self.tips)
            count['bare'] += 1
        for unit,old in self.units({req},count):
            C = clique(unit)
            assert not req in self.unused
            if kind == 'apices':
                initial = [(P,Q) for P,Q in product(*self.page_sets)
                           if not ((P[1]|Q[1])&C)]
                assert initial
                for P,Q in initial:
                    revised = [(s,u,F) for s,u,F in choices if u == Q[0] and
                               (s == P[0] if not P[1]&Q[1] else s != P[0])]
                    assert revised
                    if P[1]&Q[1]:
                        count['tip switches'] += 1
                    for s,u,F in revised:
                        assert not (F&C)-{edge('b',s)}
                        assert any(not H & (F|{req}) for H in packings(unit))
            else:
                assert choices
                for s,u,F in choices:
                    assert any(not H & (F|{req}) for H in packings(unit))

    def mixed(self, kind, count):
        t = self.tips[0]
        iof = (kind == 'one leg triple')
        if kind == 'type3 at apex':
            fixed = ['vab','vf'+t]
        elif kind == 'type3 at head':
            fixed = ['bav','bf'+t]
        elif iof:
            v = self.tips[1]
            fixed = ['ijd','ix'+t,'if'+v]
        else:
            fixed = ['abc','ax'+t]
        forms = []
        for chosen in product(*self.page_sets):
            s = chosen[0][0]
            if kind == 'type3 at apex' and s == 'a':
                continue
            if kind == 'type3 at head' and s == t:
                continue
            if iof and s == v:
                continue
            if len(chosen) == 2:
                u = chosen[1][0]
                if t in (s,u):
                    continue
                if self.two[0][0] == 'a' and self.two[1][0] == 'b' and s == u:
                    continue
                # In the c,c case the prior pair lemma already forbids
                # the two cross identifications of opposite base vertices.
                if self.two[0][0] == 'c' and self.two[1][0] == 'c':
                    assert s != 'g' and u != 'f'
            forms.append(self.insert(fixed,chosen))
        assert forms
        count['choices'] += len(forms)
        needs = set().union(*(clique(tri) for tri in fixed)) - self.old
        for unit,old in self.units(needs,count):
            C = clique(unit)
            roots = C & needs
            if iof:
                incident = links(('i'+t, 'i'+v))
                private = links(('x'+t, 'f'+v))
                assert roots <= incident or (roots <= private and len(roots) == 1)
            else:
                assert len(roots) == 1
            for F in forms:
                extra = (F&C)-roots
                if iof:
                    assert not extra
                else:
                    # At most one extra unused side to avoid, incident
                    # to the requested edge in this unit.
                    assert len(extra) <= 1
                    if extra:
                        assert set(next(iter(extra))) & set(next(iter(roots)))
                        count['one extra'] += 1
                changes = [H for H in packings(unit) if not H&F]
                assert changes
                if iof and len(roots)==1:
                    for shared in C-old:
                        if roots <= incident and 'i' not in shared:
                            continue
                        if any(shared not in H for H in changes):
                            continue
                        assert roots <= private and len(unit)==4
                        assert not set(shared)&set(next(iter(roots)))
                        count['mandatory opposites'] += 1


def audit_shapes():
    cases = [
        ('type3 at apex', ['vbc'], ['vaf'], 'ab', 'vab'),
        ('type3 at head', ['vbc'], ['baf'], 'av', 'bav'),
        ('heads', ['vbc','wbd'], [], 'vw', 'vbw'),
        ('chain', ['vbc','wvd'], [], 'bw', 'vbw'),
        ('apices', ['vbc','vde'], [], 'bd', 'vbd'),
        ('one leg triple', ['jdw'], ['ijx','idf'], '', 'ijd')
    ]
    for a,b in product(('acf','caf'), ('bcg','cbg')):
        cases.append(('two leg triple '+a+b,[a,b],['abx'],'','abc'))
    for name,*args in cases:
        count = Counter()
        for obj in Layout(*args).instances():
            count['layouts'] += 1
            if not obj.three:
                obj.two_leg_pair(name,count)
            else:
                obj.mixed(name,count)
        assert count['layouts']
        print(name,dict(sorted(count.items())),flush=True)


if __name__ == '__main__':
    audit_shapes()
