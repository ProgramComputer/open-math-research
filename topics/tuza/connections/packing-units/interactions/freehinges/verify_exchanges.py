"""Check the proposed local exchanges for the non-leg case of T1.

No graph file or third-party package is needed. For each abstract exchange
we test all possible collisions of two inserted edges, including arbitrary
identification of symbols compatible with the stated inequalities.
"""
from itertools import combinations, product


def edge(a, b):
    return ''.join(sorted((a, b)))


def edges(vertices):
    return {edge(a, b) for a, b in combinations(vertices, 2)}


def conflict(words, red, distinct, identifications):
    """Does even the least identification imply a contradiction?

    Words refer to distinct owners. The conditions tested are hereditary
    under further identifications. A loop always gives a contradiction.
    """
    symbols = set(''.join(words + red + distinct))
    img = {v: v for v in symbols}
    for a, b in identifications:
        x, y = img[a], img[b]
        img = {v: (x if w == y else w) for v, w in img.items()}
    def rename(w):
        return ''.join(img[v] for v in w)
    if any(len(set(rename(s))) < len(s) for s in words + red + distinct):
        return True
    blue, legs, hinges = set(), set(), set()
    reds = {edge(*rename(f)) for f in red}
    for w in words:
        a, b, c, d = rename(w)
        tri = edges(a+b+c)
        if tri & blue:
            return True
        blue.update(tri)
        legs.update((edge(a,b),edge(a,c)))
        hinges.add(edge(a,d))
        reds.update((edge(b,d),edge(c,d)))
    if blue & reds or hinges & (legs | reds):
        return True
    for a in set(img.values()):
        ns = {v for f in reds if a in f for v in f if v != a}
        if edges(ns) & (reds | legs):
            return True
    return False


def verify(name, removed, inserted, red='', other='', distinct=''):
    removed = removed.split()
    words = removed + other.split()
    red, distinct, inserted = red.split(), distinct.split(), inserted.split()
    assert not conflict(words, red, distinct, [])
    permitted = {edge(*f) for f in red}
    for a,b,c,d in words:
        permitted.update([edge(b,d),edge(c,d)])
    for w in removed:
        permitted.update(edges(w[:3]))
    assert len(inserted) == len(removed) + 1
    used = []
    for t in inserted:
        tri = edges(t)
        assert len(tri) == 3 and tri <= permitted, (name,t,tri - permitted)
        used.extend(tri)
    n = 0
    # Any loop on an inserted edge is already impossible because all
    # insertions are made out of specified red or packed edges.
    for f,g in combinations(used,2):
        for h in [g, g[::-1]]:
            assert conflict(words, red, distinct, zip(f,h)), (name, f,h)
            n += 1
    print(name, len(removed), len(inserted), n)
    return n


def old_marks():
    # Try both colors at both ends, and both possibilities for the
    # connector-owner count when the two connectors are blue.
    total = 0
    for tag,group,insertion,neq in (
        ('different', 'vztx wzbx utdx', 'vzw vtu xzb xtd', 'wu bd'),
        ('two', 'vztx wzbx uzcx utbx', 'vzw vtu uzb xtb xzc', 'wu bc')):
        for i,j in product((0,1),repeat=2):
            red = ('vw ' if not i else '') + ('vu' if not j else '')
            owners = (' vwaf' if i else '') + (' vugk' if j else '')
            pages = (' waf' if i else '') + (' ugk' if j else '')
            total += verify(tag+str(i)+str(j), group+owners, insertion+pages,
                            red, distinct=neq)
        total += verify(tag+'-one', group+' vwuf',insertion+' wuf',distinct=neq)
    return total


def opposite_end():
    w = 'vztx wzbx hbrx vwaj'
    t = 'vzw wbh xzt xbr waj'
    return (verify('opposite-red',w,t,'wh',distinct='rt jh') +
            verify('opposite-blue',w+' whcp',t+' hcp',distinct='rt'))


def cycle():
    # The first exchange may use the connector owner A itself at p=t.
    # The other cases use a separate owner or a red connector.
    a = 'vztx wzbx hbrx vwah paqh'
    b = 'vzw whb xzt xbr vap haq'
    c = 'krzx lzdx utbx nrdx wksn klej'
    red = 'vu wh kn'
    neq = 'vwkl ztbrd uk ul uw'
    total = verify('cycle-red',a,b,red+' vp',c,neq)
    total += verify('cycle-t',a.replace('p','t'),b.replace('p','t'),red,c,neq)
    total += verify('cycle-extra',a+' vpci',b+' pci',red,c,neq+' ix')
    total += verify('cycle-x',a+' vpcx',b+' pcx',red,c,neq+' cb cr')
    # At p=z, the opposite-end mark is possible. If vw also has
    # a blue mark, use the forced base wq and the connector vy.
    aa = 'vztx wzbx hbrx vwah zaqh ywqh'
    bb = 'zqw haq vyw xzt xbr vaz wbh'
    total += verify('cycle-z-t',aa.replace('y','t'),bb.replace('y','t'),red,c,neq)
    total += verify('cycle-z-extra',aa+' vyci',bb+' yci',red,c,neq+' ix')
    total += verify('cycle-z-x',aa+' vycx',bb+' ycx',red,c,neq+' cb cr')
    total += verify('cycle-b','wzbx vwah krzx vpbx wksn',
                    'wha xbp vwb ksn kwz xrz',red,
                    'vztx lzdx utbx hbrx nrdx klej paqh',neq)
    # e=v would give the directed triangle v->w->k->v.
    # j=v would make lv red, giving the owner at v a second mark at z.
    total += verify('cycle-r','vztx utbx krzx lzdx vprx klej',
                    'xpr xzd xtb vzr klz vtu lej',red,
                    'wzbx vwah hbrx nrdx wksn paqh',neq+' ev jv')
    total += verify('cycle-z-b','wzbx vwah krzx vybx wksn',
                    'wha xby vwb ksn kwz xrz',red,
                    'vztx lzdx utbx hbrx nrdx klej zaqh ywqh',neq)
    total += verify('cycle-z-r','vztx utbx krzx lzdx vyrx klej',
                    'xyr xzd xtb vzr klz vtu lej',red,
                    'wzbx vwah hbrx nrdx wksn zaqh ywqh',neq+' ev jv')
    return total


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    print('case removed inserted edge-alignments')
    total = old_marks() + opposite_end() + cycle()
    print('PASS', total)
