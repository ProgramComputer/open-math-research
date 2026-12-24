"""Independent check of cycle exchanges by enumerating vertex quotients.

Each case includes enough of the cycle to
test one exchange. Repeated mentions of the same owner are permitted,
provided its apex, base and chosen tip agree. Packed-edge coincidences
otherwise disqualify the quotient, as do red-versus-packed collisions,
loops and forbidden hinge colors. We don't need maximality tests.
"""
from collections import Counter


def edge(i, j):
    return tuple(sorted((i, j)))


def triangle(i, j, k):
    return [edge(i, j), edge(j, k), edge(k, i)]


def owner(a, b, c, d):
    return (a, *edge(b, c), d)


def check(name, words, reds, fixed, free, neq, remove, insert):
    words = words.split()
    reds = reds.split()
    remove = remove.split()
    insert = insert.split()
    neq = neq.split()
    symbols = ''.join(fixed) + free
    assert len(set(symbols)) == len(symbols)
    assert set(symbols) == set(''.join(words + reds + neq))
    val = {x: i for i, row in enumerate(fixed) for x in row}
    tot = Counter()
    def step(depth, n):
        # Work with all known incidences, even in a partial assignment.
        blue = {}
        red, legs, hinges = set(), set(), set()
        for word in neq + words + reds:
            row = [val[i] for i in word if i in val]
            if len(row) != len(set(row)):
                return
        for pair in reds:
            if all(i in val for i in pair):
                red.add(edge(*(val[i] for i in pair)))
        for word in words:
            a, b, c, d = (val.get(i) for i in word)
            for u in (b,c):
                if u is not None and d is not None:
                    red.add(edge(u,d))
                if u is not None and a is not None:
                    legs.add(edge(u,a))
            if a is not None and d is not None:
                hinges.add(edge(a,d))
            if None not in (a,b,c,d):
                own = owner(a,b,c,d)
                for e in triangle(a,b,c):
                    if blue.setdefault(e, own) != own:
                        return
        if red.intersection(blue) or red.intersection(legs) or hinges.intersection(red | legs):
            return
        if depth < len(free):
            x = free[depth]
            for m in range(n+1):
                val[x] = m
                step(depth+1, max(n, m+1))
            del val[x]
            return
        def values(w):
            return tuple(val[x] for x in w)
        removed = set(owner(*values(w)) for w in remove)
        assert len(removed) == len(remove), (name, 'merged', val)
        new = [e for w in insert for e in triangle(*values(w))]
        assert len(set(new)) == 3*(len(removed)+1) == len(new), (name, 'collision', val)
        assert all(i != j and ((i,j) in red or blue.get((i,j)) in removed) for i,j in new), (name, 'unavailable', val)
        tot['quotients'] += 1
        tot['merged background'] += len(set(blue.values())) < len(words)
    step(0, len(fixed))
    assert tot['quotients'], name
    print(name, tot['quotients'], tot['merged background'])


def cases():
    # The same backbone works in both initial exchanges.
    # x,z,t,b,r,v,w,h are distinct by the cycle, owner colors and wh red.
    # Each string in fixed is a single vertex. Each free symbol may reuse
    # any existing vertex or introduce the next new one.
    core = 'vztx wzbx hbrx vwah '
    corefix = list('xztbrvwh')
    for z in (False, True):
        suffix = 'zaqh ywqh' if z else 'yaqh'
        remove = core + suffix
        insert = 'zqw haq vyw xzt xbr vaz wbh' if z else 'vzw whb xzt xbr vay haq'
        if not z:
            check('red', remove, 'wh vy', corefix, 'ayq', 'yz', remove, insert)
        tag = 'z' if z else 'nonz'
        rep = lambda w: w.replace('y', 't')
        check(tag + '-t', rep(remove), 'wh', corefix, 'aq', '', rep(remove), rep(insert))
        check(tag + '-other', remove + ' vyci', 'wh', corefix, 'ayqci', 'yz yt ix', remove + ' vyci', insert + ' yci')
        check(tag + '-x', remove + ' vycx', 'wh', corefix, 'ayqc', 'yz yt cb cr', remove + ' vycx', insert + ' ycx')
        check(tag + '-b', remove + ' vybx kzrx wksn nrdx', 'wh kn', corefix+list('knd'), 'ayqs', 'yz yt',
              'wzbx vwah kzrx vybx wksn', 'wha xby vwb ksn kwz xrz')
        # u=n is the possible coincidence among the specified apices.
        for same in (False, True):
            check(tag + '-r-' + ('same' if same else 'distinct'), remove + ' vyrx kzrx lzdx utbx nrdx klej', 'wh kn vu',
                  corefix + ['k','d','l'] + (['un'] if same else ['u','n']), 'ayqej', 'yz yt ev jv',
                  'vztx utbx kzrx lzdx vyrx klej', 'xyr xzd xtb vzr klz vtu lej')

if __name__ == '__main__':
    assert __debug__
    cases()
