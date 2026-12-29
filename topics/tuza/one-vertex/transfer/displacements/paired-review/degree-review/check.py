"""Exact local support, rank and boundary checks. No import from tuza-rows-audit."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit import parse, pairs, side, triangles, rank

assert __debug__


def subsets(X):
    for k in range(len(X) + 1):
        for group in combinations(sorted(X), k):
            yield frozenset(group)


def four_set():
    vertices = set("0123")
    graphs = [G for G in subsets(pairs("0123")) if not triangles(G)]
    cnt = Counter()
    for incoming in subsets(vertices):
        if len(incoming) < 2:
            continue
        for dirty in subsets(pairs(sorted(incoming))):
            if len(set("".join(dirty))) != 2*len(dirty):
                continue
            candidates = []
            for G in graphs:
                if any(sum(v in e for e in G) < 2 for v in incoming):
                    continue
                clean = {e for e in G - dirty if incoming.intersection(e)}
                if any(len(set(e + f)) == 4 for e, f in combinations(clean, 2)):
                    candidates.append((G, clean))
            for (A, P), (B, Q) in product(candidates, repeat=2):
                if any(len(set(e + f)) == 4 for e, f in product(P, Q)):
                    continue
                cnt[len(incoming), len(dirty)] += 1
                for G in (A, B):
                    assert all(sum(v in e for e in G) == 2 for v in incoming)
                if len(incoming) == 2:
                    # Ignore the optional edge between the two non-incoming heads.
                    X, Y = ({e for e in G if incoming.intersection(e)} for G in (A, B))
                    assert len(X) == len(Y) == 3
                    assert X & Y == pairs(sorted(incoming))
                    assert X | Y == pairs("0123") - pairs(sorted(vertices - incoming))
                else:
                    assert len(A) == len(B) == 4
                    assert len(A & B) == 2 and set("".join(A & B)) == vertices
                    assert dirty and dirty <= A & B
    print("ordered four-set cases by (incoming, dirty)", sorted(cnt.items()))


N = "abB ahH akK ajJ cbR ckS chU cjV acT bjT "
O = "BH HK KJ JB RS SU UV VR "


def augment():
    # No proposed replacement triangles are supplied to the packing solver.
    # For an extra contact on TP, identify P with each old cycle tip in turn.
    choices = [("", "", "hT"), ("hkT", "", "cB"), ("hkT czB", "", ""),
               ("hkT azA alL", "AL", "zB"), ("hkT azA alL ziB", "AL", "")]
    for who, p in product("ij", "PBHKJRSUV"):
        if who == "j" and p in "JV":
            continue  # jJ and jV are already in native triangles.
        choices.append(("hiT " + who + "u" + p, "T" + p, ""))
    cnt = Counter()
    for more, labels, legs in choices:
        f, m, spokes, *_ = parse((N + more, O + labels, "", legs))
        q = len((N + more).split())
        gain = rank(triangles((f - m) | spokes)) - q
        assert gain > 0
        cnt[q, gain] += 1
    print("local packing cases by (owners, gain)", sorted(cnt.items()))


def test(case):
    f, m, spokes, heads, _, bases, mates = parse(case)
    adj = {}
    for tri in triangles(f - m):
        row = heads.intersection(tri)
        if len(row) != 1:
            continue
        a, = row
        r, s = sorted(set(tri) - row)
        adj.setdefault(a + r, set()).add(a + s)
        adj.setdefault(a + s, set()).add(a + r)
    assert all((a, r) in mates for a, r in adj)
    assert all((a + r not in adj or b + r not in adj) for (a, b), r in bases.items())
    ranks = tuple(rank(triangles(edges)) for edges in (f, f - m, (f - m) | spokes))
    assert ranks == (len(bases),)*3
    return f, adj, ranks


def examples():
    for more, labels, matching, legs in [
            ("hiT", "", "TZ", "aZ"), ("hiT klT", "", "TZ", "aZ"),
            ("hkT juP jvQ jwD kmE knF koG", "TP PD DQ QT TE EG GF FT", "BR KS TZ", "cZ"),
            ("hkT ziB zbA zlL zeM zoO fbW flX feY foZ", "AL LM MO OA WX XY YZ ZW", "AW LX BN JV", "iN"),
            ("hkT ziB zaA zbD zhL zjF iaI ibY ijW ihZ zrM ipN gbE gjP giQ gmG",
             "LA AD DF WI IY YZ FM ML WN NZ EP PQ QG GE", "DE FP BQ JV", "")]:
        f, adj, ranks = test((N + more, O + labels, matching, legs))
        assert min(map(len, adj.values())) == 2
        assert "aT" not in adj and "cT" not in adj
        inc = "".join(z for z in "bhjk" if side(z, "T") in f)
        assert inc == ("bhj" if more == "hiT" else "bhjk")
        assert "hkT" in more or not ({"bT", "jT"} & adj.keys())
        print("degree examples", ranks, "incoming", inc)


def boundary():
    native = N + "hiT ikP jkQ "
    labels = O + "TP TQ"
    for other, extra in [("", ""), ("", "kB"), ("kzB", ""), ("", "hJ"), ("hzJ", "")]:
        f, adj, ranks = test((native + other, labels, "", extra))
        assert all(len(adj[row + tip]) == 2 for row, tips in (("a", "BHKJ"), ("c", "RSUV")) for tip in tips)
        assert adj["jT"] == {"jQ"} and adj["iT"] == {"iP"}
        assert all(v not in adj for v in ["aT", "cT", "hT", "bT"])
        assert side("k", "T") not in f
        print("weak three-head case", other or extra or "plain", ranks)
    owners = "abR apP aqL arM asN acT ahS agV chV gzQ bzT zwW huY"
    f, adj, ranks = test((owners, "RP PL LM MN NR TS VQ TW VY", "", ""))
    assert all(len(adj["a" + z]) == 2 for z in "RPLMN")
    assert adj["aT"] == {"aS"} and "aV" not in adj and "cV" not in adj
    assert {"gV", "hV", "zT"} <= adj.keys()
    assert all(pairs(t) <= f for t in ("abT", "acV", "chV"))
    print("weak receiver followed by two active opposites", ranks)


if __name__ == "__main__":
    four_set()
    augment()
    examples()
    boundary()
