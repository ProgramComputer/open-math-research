"""Independent exact rank checks for the local switches of shared.md."""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit import rank, triangles, side, pairs

if not __debug__:
    raise SystemExit("Enable assertions.")


def test(owners, labels, extra=()):
    native = set().union(*(pairs(t) for t in owners))
    assert len(native) == 3 * len(owners)
    f = native | {side(*z) for z in labels + list(extra)}
    heads = set(v for v in "".join(f) if v.islower())
    k = f | {side("x", h) for h in heads}
    # Find an augmentation from the full graph without a proposed addition list.
    gain = rank(triangles(k)) - len(owners)
    assert gain > 0
    return gain


def early():
    out = []
    # Assign the two c-row columns to R,S. The extra a-row neighbor
    # uses the outside head of the c-owner at S.
    for at_r, at_s in ("dk", "kd"):
        fixed = ["abR","ahS","acT","c"+at_r+"R","c"+at_s+"S","a"+at_s+"J"]
        # Native edges at T are a matching. A fresh letter denotes an
        # auxiliary endpoint away from the four named columns.
        choices = [([t+"T" for t in (u,v) if t],
                    [z+"T" for z,o in zip("bd",(u,v)) if not o])
                   for u,v in product(("", "bk", "bi"), ("", "dh", "du"))]
        choices.append((["bdT"], []))
        for more, free in choices:
            out.append(test(fixed + more, ["RS","RJ"], free))
    return out


def terminal():
    out = []
    for p, l, r in product("RS", "dk", "bh"):
        if p == "S" and (l == "d" or r == "b"):
            # dSL or bRJ would activate both legs of cdS or abR.
            continue
        q = "S" if p == "R" else "R"
        v,w = ("J","L") if p == "R" else ("L","J")
        own = ["acT","abR","ahS","cd"+p,"ck"+q,"ajJ","a"+l+"L",
               "cy"+v,"c"+r+w,"bjT","dyT"]
        out.append(test(own, ["RS","RJ","JL",p+v]))
    return out


print("early rank gains", *early())
print("terminal rank gains", *terminal())
# Two through four rows on exactly the same five ordinary labels.
for count in (2,3,4):
    heads = iter("abcdefghijklmnopqrstuvwyz")
    places = "RSTUV"
    labels = [side(a,b) for a,b in zip(places, places[1:]+places[:1])]
    ns = []
    for i in range(count):
        a = next(heads)
        ns += [a+next(heads)+t for t in places]
    f = set().union(*map(pairs,ns)) | set(labels)
    k = f | {side(v,"x") for v in set("".join(f)) if v.islower()}
    old = triangles(f)
    assert len(old) == 10*count
    assert rank(old) == rank(triangles(k)) == 5*count
    print("shared cycle", count, "rows", len(old), "old triangles, rank", 5*count)
