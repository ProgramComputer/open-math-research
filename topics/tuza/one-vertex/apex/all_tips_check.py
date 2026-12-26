"""Direct edge-set checks of the exchanges in Lemmas 9–12 and 14.

A lowercase symbol stands for a head, an uppercase symbol for an exterior
vertex. Rows label distinct vertices with distinct symbols. A page tip
that is not otherwise named gets a new symbol. No graph package is used.
"""

from itertools import combinations


def edges(t):
    return {frozenset(p) for p in combinations(t, 2)}


def check(owners, red, replacements):
    packed = set()
    unused = {frozenset(e) for e in red.split()}
    items = owners.split()
    for item in items:
        t, tip = item[:3], item[3]
        assert len(set(item)) == 4, item
        assert not packed & edges(t)
        packed.update(edges(t))
        unused.update(frozenset((v, tip)) for v in t if v.islower())
    assert not packed & unused
    new = replacements.split()
    assert len(new) == len(items) + 1
    used = set()
    for t in new:
        assert len(set(t)) == len(t) == 3
        assert not edges(t) & used, (items, t, new)
        used.update(edges(t))
    assert used <= packed | unused, (items, new, used - packed - unused)


PAIR = "abRc cdRa "
FRINGE = PAIR + "bzSc "


def exceptional():
    rows = (
        ("bzSc", "RS", "Rac RSb abd bcz"),
        ("azSc", "RS", "Rbc RSa abd acz"),
        ("bfhc fgRc", "", "Rac Rbf abd bhc fgc"),
        ("afhc fgRc", "", "Rbc Raf abd ahc fgc"),
    )
    for extra, red, new in rows:
        check(PAIR + extra, red + " bd", new)
        check(PAIR + extra + " bdly", red, new + " bly")
    return 2 * len(rows)


def terminal():
    def row(kind, switch, tip):
        if not switch:
            if kind == "E":
                return "abRd aeSd", "RS", "aRS bRd aed"
            return "abRd ahfd hgRd", "", "ahR bRd afd hgd"
        if kind == "E":
            return "cjV" + tip, "RV", "cRV cj" + tip
        return "cjl" + tip + " jkR" + tip, "", "cjR cl" + tip + " jk" + tip

    for first in "EP":
        a, r, t = row(first, False, "d")
        check(a + " dcRt", r, t + " dct")
        for second in "EP":
            b, s, u = row(second, True, "t")
            check(a + " dcRt " + b, r + " " + s, t + " " + u)
            # Now take a second incoming member, with tip c and target cR.
            if second == "E":
                b, s, u = "jkRc jlVc", "RV", "jRV kRc jlc"
            else:
                b, s, u = "jkRc jlmc lnRc", "", "jlR kRc jmc lnc"
            check(a + " dcRt " + b, r + " " + s, t + " " + u)
    return 10


def fringe():
    check(PAIR + "bfhc fgRc", "", "Rbf Rad Rcg abc cfh")
    rows = (
        ("afzc fgRc", "Raf Rcg RSb abz acd cfz"),
        ("afhc fgRc", "Raf Rcg RSb acd bcz cfh"),
        ("cfha fgRa", "Rad Rcf RSb ach bcz afg"),
    )
    for extra, new in rows:
        check(FRINGE + extra, "RS", new)
    rows = (
        ("ayTc", "RSb RTa Rcd bcz ayc"),
        ("cyTa", "RSb RTc Rad bcz cya"),
        ("dyTa", "RSb RTd Rac bcz dya"),
    )
    for extra, new in rows:
        check(FRINGE + extra, "RS RT", new)
    return 7


def flags():
    check(FRINGE + "bfTc zafc agSc", "RS ST", "Saz Rad Rbc STb abf acg czf")
    check(FRINGE + "bfTc zafc fgSc", "RS ST", "STb Rad Rbc Szf abf acz cfg")
    check(FRINGE + "bghc gaSc zahc", "RS", "abz RSa Rbc Sbg acd agh czh")
    return 3


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    n = exceptional() + terminal() + fringe() + flags()
    print(f"PASS. {n} exchange templates.")
