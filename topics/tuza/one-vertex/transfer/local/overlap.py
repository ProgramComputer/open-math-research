"""The crossed ordinary label in support.md. Requires the adjacent audit.py."""
from audit import all_triangles, edges, feasible, names, rank

native = 'asA atB auC avD awE bsF btG buH bvI bwJ dfK dgL dhM diN djO efP egQ ehR eiS ejT akU dlV dsU afV kyW lzX'
N = names(native)
M = names('AF BG CH DI EJ KP LQ MR NS OT UW VX')
ordinary = names('AB BC CD DE EA FG GH HI IJ JF KL LM MN NO OK PQ QR RS ST TP UV')
W = names('sAF tBG uCH vDI wEJ fKP gLQ hMR iNS jOT kUW lVX')
H = set(''.join(t[:2] for t in native.split()))
rows = set('abde')
bases = {t & H for t in N}
X = {frozenset('x'+h) for h in H}
F = set().union(*(edges(t) for t in N)) | M | ordinary
assert __debug__
assert len(N) == len(bases) == 26 and not all_triangles(bases)
assert len(set().union(*M)) == 2*len(M) and not set().union(*M) & H
T, T0, K = [all_triangles(E) for E in (F, F-M, (F-M)|X)]
assert T-T0 == W
assert {t for t in T0-N if len(t & H) == 2} == names('asU dfV')
assert all(t & rows for t in T0-N)
assert {t for t in T0 if t-H == set('UV')} == names('aUV dUV')
assert all(not t & rows for t in W)
ranks = [rank(t,N) for t in (T,T0,K)]
print('ranks',*ranks)
assert ranks == [26]*3
unblocked = {t for t in N if not any(len(t & w) == 2 for w in W)}
assert unblocked == names('dsU afV')
roots = N-unblocked-names('akU dlV kyW lzX')
assert len(roots) == 20
legs = {t - (H-rows) for t in roots}
cycles = names('aAB aCD bFG bHI dKL dMN ePQ eRS')
vc = names('aA aC aE bF bH bJ dK dM dO eP eR eT')
full = all_triangles(F|X)


def missed(buy):
    assert buy <= F|X
    return {t for t in full if not edges(t) & buy}


assert missed(bases|M|vc) == names('aUV dUV')
print('omitting both displaced payments misses aUV and dUV')
for select, replace, new, moved, remaining, target in [
        ('aUV', 'afV', 'dfV', 'akU', 'dU', 'dV'),
        ('dUV', 'dsU', 'asU', 'dlV', 'aV', 'aU')]:
    packing = W | (unblocked-names(replace)) | names(new) | cycles | names(select)
    assert feasible(packing,T) and len(packing) == 23
    spoke = (bases-{t & H for t in roots|names(moved)}) | M | legs
    spoke |= names('ax bx dx ex dU aV aU dV')
    base = bases | M | vc | names(remaining) | names(replace[0]+replace[2])
    assert not missed(spoke) and not missed(base)
    assert len(spoke) == 45 and len(base) == 52
    cut_left = (spoke - names(target)) | names(new[:2])
    assert not missed(cut_left) and len(cut_left) == 45
    print('choose', select, 'packing', len(packing), 'spoke', len(spoke),
          'other minimum cut', len(cut_left), 'base', len(base))
