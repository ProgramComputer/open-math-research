"""Partial local audit of equal-geometry.md. Uses only Python 3 standard library.

Enumerate identifications of the two virtual-owner pairs in a common-tip
exchange. A surviving identification is a possibility only. We use necessary
conditions without testing global maximality. Check the actual new triangles
before local units change, then check forced use of Jq by P separately.
"""
from collections import Counter
from itertools import combinations, product


def edge(a,b):
    assert a != b
    return ''.join(sorted(a+b))


def clique(word):
    return {edge(a,b) for a,b in combinations(word,2)}


def substitutions(variables, names):
    if not variables:
        yield {}
        return
    a=variables[0]
    for b in names+a:
        for later in substitutions(variables[1:],names+(a if a==b else '')):
            yield {a:b,**later}


def packings(word):
    ts=[clique(a) for a in combinations(word,3)]
    if len(word)==4:
        return ts
    return [a|b for a,b in combinations(ts,2) if a.isdisjoint(b)]


def fixed_unit(prefix):
    # For both P and N, all replacements use the edge Jq for a fixed q.
    # The other edge at J must be Jr or Jt, respectively.
    J, keep, omit=prefix
    q='q'
    count=0
    for word in (prefix+'q',prefix+'qo'):
        for old in packings(word):
            if not old & {edge(J,omit), edge(keep,omit)}:
                continue
            assert any(not new & {edge(J,omit),edge(keep,omit)}
                       and {e for e in new if J in e}=={edge(J,q),edge(J,keep)}
                       for new in packings(word))
            count+=1
    return count


def forced(q, J, R, owners):
    # q can be the tip z if the indicated clique could consume Jz.
    word=J+'rt'+q
    if len(set(word))!=4:
        return False
    ri=R|clique(word)
    if any(ri & clique(a) for a,_ in owners):
        return False
    for a,t in owners:
        for u,v in combinations(a,2):
            for x in set(''.join(ri))-{u,v,t}:
                if edge(x,u) in ri and edge(x,v) in ri:
                    return False
    return True


def run():
    count=Counter()
    types=set()
    # J may denote either i or j. The layout itself labels the partner root i.
    # The only possible identification in the initial six terminals is d=e.
    for same,D,C in product((False,True),repeat=3):
        names='xytpfvgkijrbd'+('' if same else 'e')
        for sub in substitutions(('wz' if D else '')+('hl' if C else ''),names):
            if same:
                sub['e']='d'
            def val(word):
                return ''.join(sub.get(c,c) for c in word)
            def E(ab):
                return edge(*val(ab))
            raw=['ijxt','rbyt','idfv','regk']
            if D: raw.append('jdwz')
            if C: raw.append('behl')
            if any(len(set(val(a)))!=4 for a in raw):
                continue
            owners=[(val(a)[:3],val(a)[3]) for a in raw]
            owner_edges=set().union(*(clique(a) for a,_ in owners))
            if len(owner_edges)!=3*len(owners):
                continue
            residual=clique('xytp')|clique('fvyp')|clique('gkxp')
            for a,t in owners:
                residual.update(edge(t,i) for i in a)
            if not D: residual.add(E('jd'))
            if not C: residual.add(E('be'))
            if owner_edges & residual:
                continue
            if any(edge(x,u) in residual and edge(x,v) in residual
                   for a,t in owners for u,v in combinations(a,2)
                   for x in set(''.join(residual))-{u,v,t}):
                continue
            # Distinct tips on a three-owner triangle. Some exclusions come
            # from uniformity, competing labels, and the contact lemmas.
            forbidden=['dx','dt','dp','ey','et','ep','ik','jk','ig','jg','bv','rv']
            if D:
                if val('z') in 'tv' or val('w') in 'ijxydtvpf':
                    continue
                forbidden+=['wi','wx','wt','wf','wv','zi','zx','zf']
            if C:
                if val('l') in 'tk' or val('h') in val('rbyxetkgp'):
                    continue
                forbidden+=['hr','hy','ht','hg','hk','lr','ly','lg']
            if any(len(set(val(ab)))==2 and E(ab) in residual for ab in forbidden):
                continue
            assert not D or (val('w') not in 'xytpfvgkijrb' and val('z') not in 'xytpfvgkijd')
            assert not C or (val('h') not in 'xytpfvgkijrb' and val('l') not in val('xytpfvgkrbe'))
            count['maps']+=1
            for kind in ('section2','neither','section3'):
                for J in 'ij':
                    I=next(c for c in 'ij' if c!=J)
                    if C and (val('l') in 'ij') != (kind=='section2'):
                        continue
                    if C and kind=='section2' and val('l')!=J:
                        continue
                    if kind=='neither' and any(E(c+'r') in residual for c in 'ij'):
                        continue
                    if kind=='section2':
                        if E(J+'r') in residual or E(I+'b') in residual:
                            continue
                        if not C and E(J+'e') in owner_edges:
                            continue
                        alpha=I
                        gamma='b'
                    else:
                        if kind=='section3' and (E(I+'r') in residual or E(J+'b') in residual):
                            continue
                        if kind=='section3' and E(J+'r') in owner_edges:
                            continue
                        alpha=J
                        gamma='r'
                    # Only try compatible spoke configurations. A starred D
                    # means actual switch to dz when jz was unused.
                    pages=[''] if not D else ['jwz','dwz']
                    if kind=='section3' and J=='j' and D:
                        if val('z')=='r':
                            pages.append('r*')
                        elif forced(val('z'),J,residual,owners):
                            pages.append('q*')
                    if C:
                        comparison=['bhl'] if kind=='section2' else ['bhl','ehl']
                    else:
                        comparison=['']
                    for page,other in product(pages,comparison):
                        switched=page.endswith('*')
                        dpage='dwz' if switched else page
                        triangles=['ijd',alpha+'xt','ifv','rbe',gamma+'yt','rgk',dpage,other]
                        used=Counter(e for a in triangles for e in clique(val(a)))
                        repeated={e for e,m in used.items() if m>1}
                        allowed=set()
                        if not C:
                            spent={E('be')}
                        elif kind=='section2':
                            spent={E('bl'),E('hl')}
                        else:
                            spent={E(other[0]+'l'),E('hl')}
                        if kind=='section2':
                            allowed|=({E('iv')} if D else {E('iv'),E('jd')}) & spent
                            if dpage=='jwz' and J=='j':
                                allowed|={E('jz')} & spent
                        if D:
                            protected={E('wz')}
                            if dpage=='dwz' and not switched:
                                protected.add(E('dz'))
                            allowed|=protected & spent
                        assert repeated<=allowed, (sub,kind,J,page,other,repeated,allowed)
                        count[kind]+=1
                        if switched:
                            assert E('jz') not in used
                            assert E('dz') not in spent
                            count[page]+=1
                        if repeated:
                            count['possible charge']+=1
                        types.add((same,D,C,kind,J,switched))
    print(sorted(count.items()))
    print('case tags',len(types))
    print('fixed P and N alternatives',fixed_unit('Jrt'),fixed_unit('Jtb'))


if __name__ == '__main__':
    assert __debug__
    run()
