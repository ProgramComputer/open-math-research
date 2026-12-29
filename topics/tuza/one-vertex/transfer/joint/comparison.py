"""An example outside three earlier sufficient conditions. See README.md."""
import check
import review


def main():
    owners = 'abR ahS cdR ckS acT apW aqV cmL cnP awZ phY'
    rows = 'ac'
    ordinary, matching, extra = 'RS WV LP WZ', 'WE', 'bT dT aE'
    live = 'aT cT'

    # Each implementation starts from the input above and rebuilds the network.
    q = len(owners.split())
    cut = review.audit('triangle', owners, ordinary, matching, extra, rows,
                       live=live.split(), require_both=True)
    assert cut == 3
    check.check('triangle', owners, rows, ordinary, matching, extra, live)

    # Determine the active heads, the head triangles and all potential owners of ap.
    U = set(''.join(o[:2] for o in owners.split()))
    E = set().union(*(check.edges(o) for o in owners.split()))
    E.update(map(check.canon, (ordinary+' '+matching+' '+extra).split()))
    ts = check.triangles(E)
    contacts = {t for t in ts if len(set(t) & U) == 1}
    active = {t[2] for t in contacts if t[:2] != check.canon(matching)}
    assert active == {'a','c'} and 'ac' in E
    assert {t for t in ts if set(t) <= U} == {'ahp'}
    assert {t for t in ts if 'ap' in check.edges(t) and not set(t) <= U} == {'Wap'}
    labels = {t[:2] for t in contacts if 'Wa' in check.edges(t)}
    assert labels == {'VW','WZ','EW'}
    print('adjacent active heads ac, head triangle ahp, forced owner apW, labels', sorted(labels))

    # A cut buying the two spokes and the shared terminal switches every row
    # base. Check the resulting explicit cover, and the rank after restoring M.
    augmented = E | {check.canon('x'+a) for a in U}
    full = check.triangles(augmented)
    cover = set(map(check.canon, 'ax cx hp aR aS cR cS aT cT aW aV cL cP aZ'.split()))
    assert cover <= augmented and len(cover) == q+cut
    assert all(check.edges(t) & cover for t in full)
    used = set()
    for t in (set(owners.split()) - {'apW'}) | {'xap','aWE'}:
        check.pack(t, used, augmented)
    # Deleting WE loses at most one triangle, so the third rank bounds this rank.
    assert len(used) == 3*(q+1) and review.rank(full) == q+1
    print('cover size', len(cover), 'augmented rank', q+1)


if __name__ == '__main__':
    assert __debug__
    main()
