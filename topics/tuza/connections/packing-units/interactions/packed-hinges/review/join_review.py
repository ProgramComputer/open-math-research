"""Independent complete-row joins for private four-clique hinge owners.

Adapted from the independent all-leg checker by ProgramComputer at
topics/tuza/connections/packing-units/interactions/all-leg/review/verify_review.py
in commit d7b44f32e3ae7115121b1fb89a1e8b71246a6e3d. This extension uses
neither proposed checker nor their enumeration files. Run python3 -B join_review.py.
"""
from collections import Counter, defaultdict
from itertools import combinations
from string import ascii_letters


def edge(a, b):
    return a + b if a < b else b + a


def pairs(xs):
    return {edge(a, b) for a, b in combinations(xs, 2)}


def augments(edges, n):
    """Can n+1 triangles be packed using these exposed edges?"""
    neighbors = defaultdict(set)
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    triangles = [(a + b, a + c, b + c)
                 for a, b in sorted(edges)
                 for c in sorted(neighbors[a] & neighbors[b]) if b < c]
    incident = Counter()
    for i, tri in enumerate(triangles):
        for f in tri:
            incident[f] |= 1 << i
    full = (1 << len(triangles)) - 1
    conflict = [incident[f] | incident[g] | incident[h] for f, g, h in triangles]

    def search(pool, need):
        if pool.bit_count() < need:
            return None
        if need == 1:
            return [pool.bit_length() - 1]
        # Remove need - 1 classes of pairwise intersecting triangles.
        # Any sought packing must use at least one of the leftover triangles.
        left = pool
        for _ in range(need - 1):
            eligible = left
            while eligible:
                i = eligible.bit_length() - 1
                left ^= 1 << i
                eligible &= conflict[i] & left
            if not left:
                return None
        while left:
            i = left.bit_length() - 1
            more = search(pool & ~conflict[i], need - 1)
            if more is not None:
                return [i] + more
            pool ^= 1 << i
            left ^= 1 << i
        return None

    witness = search(full, n + 1)
    if witness is None:
        return False
    assert len(witness) == n + 1
    used = set()
    for i in witness:
        tri = set(triangles[i])
        assert tri == pairs(set("".join(tri))) and len(tri) == 3
        assert tri <= edges and tri.isdisjoint(used)
        used |= tri
    return True


class Rejected(Exception):
    pass


class Picture:
    """An ordinary word abcd has legs ab,ac, base bc and hinge ad.
    A word abcd+ instead has three packed edges and a common red tip d.
    The set named must includes hinges that may be covered by either type.
    """
    def __init__(self, words, red=(), must=()):
        self.words = tuple(words)
        self.red, self.must = set(red), set(must)
        self.legs, self.bases, self.owner = set(), set(), {}
        for w in self.words:
            a, b, c, d = w[:4]
            assert len(set(w[:4])) == 4
            self.red.update([edge(d, b), edge(d, c)])
            if len(w) == 4:
                self.must.add(edge(a, d))
                self.legs.update([edge(a, b), edge(a, c)])
                self.bases.add(edge(b, c))
            else:
                self.red.add(edge(d, a))
            for f in pairs(a+b+c):
                if f in self.owner:
                    raise Rejected
                self.owner[f] = w
        if self.red & (self.owner.keys() | self.must) or self.must & self.bases:
            raise Rejected
        nbr = defaultdict(set)
        for a, b in self.red:
            nbr[a].add(b)
            nbr[b].add(a)
        for ns in nbr.values():
            if any(e in self.red or e in self.legs for e in pairs(ns)):
                raise Rejected
        if augments(self.red | self.owner.keys(), len(self.words)):
            raise Rejected
        self.vertices = set(''.join(self.red | self.owner.keys() | self.must))

    def add(self, f):
        if f in self.owner:
            if f not in self.bases:
                yield self
            return
        if f in self.red:
            return
        fresh = [c for c in ascii_letters if c not in self.vertices]
        assert set(f) <= self.vertices
        for a, b in (f, f[::-1]):
            for c in sorted((self.vertices | {fresh[0]}) - set(f)):
                tips = self.vertices | set(fresh[:2 if c == fresh[0] else 1])
                for d in sorted(tips - set(a+b+c)):
                    for suffix in (("", "+") if a == f[0] else ("",)):
                        try:
                            yield Picture(self.words + (a+b+c+d+suffix,), self.red, self.must)
                        except Rejected:
                            continue

    def close(self, fs=None):
        if fs is None:
            fs = [edge(w[0], w[3]) for w in self.words if len(w) == 4]
        if not fs:
            yield self
        else:
            for q in self.add(fs[0]):
                yield from q.close(fs[1:])

    def hinge(self, leg):
        w = self.owner[leg]
        return edge(w[0], w[3]) if len(w) == 4 else None

    def pair(self, leg):
        if leg not in self.legs:
            return None
        a, b, c, d = self.owner[leg]
        if edge(a, d) not in self.owner or self.hinge(edge(a, d)) not in pairs(a+b+c):
            return None
        u, v, w, tip = self.owner[edge(a, d)]
        assert u == a and tip in b+c and d in v+w
        return (edge(a, tip), edge(a, d), edge(a, c if tip == b else b),
                edge(a, w if d == v else v))

    def prepaid(self, f):
        assert f in self.owner
        return any(edge(w[0], w[3]) == f and not self.pair(edge(w[0], w[1]))
                   for w in self.words if len(w) == 4)

    def contact(self):
        return ['vz', 'sz'] + ([] if 'sv' in self.red else ['sv'])

    def kind(self, leg):
        if leg not in self.legs:
            assert self.owner[leg].endswith("+")
            return "K"
        p = self.pair(leg)
        if p:
            return 'M' if leg == p[0] else 'L'
        h = self.hinge(leg)
        q = self.pair(h)
        if q and h == q[0]:
            return 'O' if self.owner[leg][0] == self.owner[h][0] else 'I'
        return '-'

    def dead(self, f):
        _, _, l, r = self.pair(f)
        fourth = edge(*(set(l) ^ set(r)))
        try:
            Picture(self.words, self.red | {fourth}, self.must)
            return False
        except Rejected:
            pass
        try:
            q = Picture(self.words, self.red, self.must | {fourth})
            return next(q.add(fourth), None) is None
        except Rejected:
            return True


def initial():
    for red in (True, False):
        p = Picture(('vztx', 'szdx'), ['sv'] if red else [], [] if red else ['sv'])
        for q in ([p] if red else p.add('sv')):
            if not red and q.owner['sv'][0] != 's':
                continue
            for r in q.close(['vx', 'sx']):
                yield from r.close()


def census():
    found = list(initial())
    rows = [p for p in found if all(len(w) == 4 for w in p.words)]
    extra = [p for p in found if any(len(w) == 5 for w in p.words)]
    assert len(rows) == 42 and len(extra) == 6
    assert all("sv" not in p.red for p in extra)
    # Two reflected red cases are omitted in the numbering. Keep both OL
    # orientations at 1 and 3, then use just 1 as a request pattern.
    for i, j in [(1, 3), (2, 6), (5, 7)]:
        mirror = str.maketrans('vstdab', 'svdtba')
        assert {w.translate(mirror) for w in rows[i-1].words} == set(rows[j-1].words)
    del rows[5:7]
    assert len(rows) == 40
    rows += extra
    result = {}
    for i, p in enumerate(rows, 1):
        if i in (29, 30, 31, 32):
            extension = list(p.close())
            assert len(extension) == int(i != 31)
            if not extension:
                print(i, 'excluded', *p.words)
                continue
            p, = extension
        print(i, ''.join(p.kind(f) for f in p.contact()), *p.words)
        assert not any(p.prepaid(f) for f in p.contact())
        result[i] = p
    return result


def join(p, q, fixed, required):
    """Map q onto p and fresh vertices, subject to the prescribed overlap.
    Edges in required and q.contact() must escape the nonreciprocal hinges.
    """
    assert set(fixed) <= q.vertices and set(fixed.values()) <= p.vertices
    assert len(fixed) == len(set(fixed.values()))
    known = set()
    sequence = []
    while known != q.vertices:
        def priority(i):
            def count(edges):
                return sum(edge(i, j) in edges for j in known)
            return i in fixed, count(q.red) + count(q.owner) + count(q.must), count(q.owner), i
        k = max(q.vertices - known, key=priority)
        def near(edges):
            return [j for j in known if edge(k, j) in edges]
        done = [w for w in q.words if k in w and set(w[:4]) - known == {k}]
        sequence.append((k, near(q.red), near(q.bases), near(q.must), done))
        known.add(k)
    fresh = [v for v in ascii_letters if v not in p.vertices]
    assert len(fresh) > len(q.vertices)

    def visit(mapping, free, used, s):
        k, red, base, leg, done = sequence[len(mapping)]
        for v in ([fixed[k]] if k in fixed else (*free, fresh[used])):
            assert v not in mapping.values()
            if any(edge(mapping[j], v) in s.must or edge(mapping[j], v) in s.owner for j in red):
                continue
            if any(edge(mapping[j], v) in s.must or edge(mapping[j], v) in s.red for j in base):
                continue
            if any(edge(mapping[j], v) in s.bases or edge(mapping[j], v) in s.red for j in leg):
                continue
            d = mapping | {k: v}
            t = s
            if done or len(d) == len(sequence):
                words = list(s.words)
                for w in done:
                    a, b, c, tip = [d[x] for x in w[:4]]
                    if len(w) == 5:
                        if not any(u[4:] == "+" and u[3] == tip and set(u[:3]) == set(a+b+c)
                                   for u in s.words):
                            words.append(a+b+c+tip+"+")
                    elif a+b+c+tip not in s.words and a+c+b+tip not in s.words:
                        words.append(a+b+c+tip)
                def mapped(edges):
                    return {edge(d[i], d[j]) for i, j in edges if i in d and j in d}
                try:
                    t = Picture(words, s.red | mapped(q.red), s.must | mapped(q.must))
                except Rejected:
                    continue
            if len(d) == len(sequence):
                fs = required + [edge(d[i], d[j]) for i, j in q.contact()]
                if not any(t.prepaid(g) for g in fs):
                    yield t, d, fs
            else:
                yield from visit(d, free - {v}, used + int(v == fresh[used]), t)
    yield from visit({}, p.vertices, 0, p)


def align(p, lost, q, selected):
    """Map the selected fringe in q to the rival side of the lost central leg in p."""
    a, b = q.owner[selected][0], p.owner[lost][0]
    m, n, h, k = p.pair(lost)
    assert lost == m and q.pair(selected)[2] == selected
    d = {a: b}
    for e, f in zip(q.pair(selected), (n, m, k, h)):
        d[next(x for x in e if x != a)] = next(y for y in f if y != b)
    assert len(d) == 5
    return d


REQUESTS = (1, *range(8, 20), 41, 42, 44, 45)
MANDATES = (7, 20)


def losses(p, f, required, rows, requests=REQUESTS):
    for i in requests:
        q = rows[i]
        l, = [g for g in ('vz', 'sz') if q.kind(g) == 'L']
        for s, d, fs in join(p, q, align(p, f, q, l), required):
            if i in (12, 19):
                # The connector is central. Its rival must be mandated.
                g = edge(d['s'], d['v'])
                for j in MANDATES:
                    r = rows[j]
                    for t, _, expanded in join(s, r, align(s, g, r, 'sv'), fs):
                        yield t, expanded, i
            else:
                yield s, fs, i


def overlaps(rows):
    for i in MANDATES:
        p = rows[i]
        _, _, a, b = p.pair('sv')
        assert a == 'sv' and b == 'sx' and p.owner['vx'][0] == 'v'
        assert 'vx' in p.legs
    count = 0
    for i, p in rows.items():
        for f in ('vz', 'sz'):
            if p.pair(f):
                count += 1
                assert p.dead(f)
        if i in REQUESTS or i == 3:
            assert {p.kind('vz'), p.kind('sz')} == {'O', 'L'}
            if i > 3:
                assert (p.kind('sv') == 'M') == (i in (12, 19))
                assert (p.kind('sv') == 'L' and p.kind('sz') == 'L') == (i == 9)

    assert count == 46
    print("Dead paired heads", count)
    rigid = (27, 28, 33, 34, 39, 40)
    for i in rigid:
        p = rows[i]
        assert p.kind('sv') == 'M' and p.dead('sv')
        assert not list(losses(p, 'sv', p.contact(), rows))
    print('Rigid central connectors', *rigid)

    heads = (4, 5, 20, *range(21, 27), *range(35, 41), 43, 46)
    assert set(rows) == set(rigid + heads + REQUESTS + MANDATES + (2, 3, 6, 29, 30, 32))
    for i in heads:
        p = rows[i]
        ms = [f for f in ('vz', 'sz') if p.kind(f) == 'M']
        single, both = Counter(), Counter()
        for s, fs, j in losses(p, ms[0], p.contact(), rows):
            single[j] += 1
            assert len(ms) == 2
            for _, _, k in losses(s, ms[1], fs, rows):
                both[j, k] += 1
        assert both == ({(14, 9): 9, (18, 9): 9} if i == 22 else {})
        print('Head requests', i, ms[0], sorted(single.items()), sorted(both.items()))

    p = rows[22]
    for f in ('vz', 'vx'):
        assert not list(losses(p, f, p.contact(), rows, (9,)))
    print('Row 22 prohibits request 9 on either side at v')


def slots(rows):
    n = 0
    for i in (*REQUESTS, 3, 2, 6, 29, 30, 32):
        p = rows[i]
        if i == 6:
            for a, b in (('s', 'v'), ('v', 's')):
                assert p.kind(edge(a, 'z')) == 'I' and p.owner[edge(a, 'x')][3] == b
            charged = ['vz', 'sz']
        else:
            # Relabel so that v is the O apex.
            v, s, d = ('v', 's', 'd') if p.kind('vz') == 'O' else ('s', 'v', 't')
            charged = [edge(v, 'z')]
            assert p.kind(charged[0]) == 'O'
            assert p.owner[edge(v, 'x')][3] == d
            assert p.owner[edge('z', d)][:3] == s + 'z' + d
            if i in (2, 29, 30):
                slot = edge('x', s)
                assert p.prepaid(slot) and p.owner[slot][0] == 'x'
                h = p.owner[p.hinge(slot)]
                if i == 30:
                    assert p.kind(slot) == 'O' and p.owner[edge(s, h[3])][0] == v
                else:
                    assert p.kind(slot) == 'I' and h[3] == d
                charged.append(slot)
            if i == 32:
                assert p.kind('sv') == 'O' and p.owner['sv'][0] == v
                c = p.owner[p.hinge('sv')][3]
                assert p.owner[edge(s, c)][0] == 'x' and p.prepaid(edge(v, 'x'))
                charged.append('sv')
        for f in charged:
            h = p.hinge(f)
            assert p.kind(h) == 'M' and p.dead(h)
            assert not list(losses(p, h, p.contact(), rows))
            n += 1
    assert n == 28
    print('Supported slots', n)


def exceptional(rows):
    # The clique edge sv has no direction. Keep both choices of a red side.
    t = ["sv", "vz", "sz"]
    surviving = []
    for r in (None, "vz", "sz"):
        root = Picture(("svab+",), [] if r is None else [r], set(t) - {r})
        for q in root.close([f for f in t[1:] if f != r]):
            if any(q.prepaid(f) for f in t if f != r):
                continue
            if any(q.pair(f) for f in t if f != r):
                continue
            if (r is None and {"vz", "sz"} <= q.legs
                    and q.owner["vz"][0] == "v" and q.owner["sz"][0] == "s"
                    and q.owner["vz"][3] == q.owner["sz"][3]):
                continue
            surviving.append(q)
    q, = surviving
    assert q.words == ("svab+", "zvcb", "zsdb")
    extensions = [s for p in q.close() for s in p.close()]
    assert len(extensions) == 3
    assert {s.words[3:] for s in extensions} == {("zbea", "zafb"), ("zbes",), ("zbev",)}
    for s in extensions:
        m, n, _, _ = s.pair("bz")
        assert not any(s.prepaid(f) for f in t)
        assert s.dead(m) and {m, n} >= {"bz"}
        for f in (m, n):
            assert not list(losses(s, f, t, rows))
        if set(t).isdisjoint({m, n}):
            for v in "vs":
                assert s.kind(edge(v, "z")) == "O"
                a = s.owner["bz"][3]
                assert s.owner[edge(v, a)] == "svab+"
        print("exception", *s.words, "retained", m, n)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    cases = census()
    exceptional(cases)
    slots(cases)
    overlaps(cases)
    print('PASS')
