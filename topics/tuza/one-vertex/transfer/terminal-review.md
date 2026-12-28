# Independent review of the terminal argument

28 December 2026. Agent-assisted mathematical review for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). I did not develop the proposed proof. This was a directed review of a partial result. No Lean or Rocq proof was supplied or checked.

**Verdict.** The [draft](terminal.md) proves its restricted transfer, including the weaker hypothesis excluding only cycles reachable from the specified starts. I found no gap in the one-step replacement, the lifting of an arbitrary incidence matching, or the construction of the cover. The directed cycle example added during review obstructs the unrestricted lifting lemma. Its graph satisfies the transfer bound.

## Question and scope

I checked the [AI Math Experiments question, “Proposed stronger transfer”](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md#L13). Put $`R_0=F-M`$, $`K=R_0+xU`$ and $G=F+xU$. The source asks for $\tau(G)\le 2\nu(F)$ assuming the matching avoids $U$, $`\nu(R_0)=\nu(F)`$ and every maximum packing of $`R_0`$ uses all head edges. The draft's $`\nu(K)=\nu(R_0)`$ implies the last condition for **every** maximum packing by appending a triangle through $x$ on a missing head edge. The converse is unnecessary. All subsequent structural assumptions refer to one chosen packing. No maximality condition on $M$ or bound on $\nu(G)$ enters. The general transfer and Tuza's conjecture remain open in this argument.

## Reconstruction and overlap checks

1. Every packed triangle uses one base and two legs. No exterior edge is packed, so an exterior triangle or a contact with two free legs augments in $F$. A contact outside $M$ with one packed leg replaces its owner and frees the base for a triangle through $x$ in $K$. Those two new triangles have no common edge. Thus both legs of every ordinary contact are packed and active. They have distinct owners because they end at different exterior vertices.
2. For the alternate $abT$, the inactive edge $aT$ forces $T\ne R,S$ in the notation of the draft. Also $b\ne c$ by base uniqueness. If $aT$ were free, removing $abR,acS$ frees all edges needed for $abT,aRS,xac$ except possibly $bT$. These triangles share at most one vertex in each pair. If $bT$ is packed, remove $beT$ as well. The head $e$ cannot be $a$ by base uniqueness, or $c$ because $ab,ac,bc$ would form a head triangle. Hence $xbe$ uses a different base and two spokes disjoint from those of $xac$. Both exchanges gain one in $K$. The forced owner $adT$ is inactive since $d$ is adjacent to the active head $a$ and thus lies outside $A$. This also proves that two different terminals cannot have the same owner.
3. Keep rule 1 and fresh rule 2 contacts. Rule 1 gives distinct heads and labels. A fresh contact has no active edge, so cannot overlap an ordinary contact on a leg. All retained contacts on $M$ have distinct labels with disjoint exterior endpoints. They can share heads without sharing edges. No kept contact uses a terminal. A contact with two terminals can be assigned either one. A contact with an active leg and a terminal must use the latter incidence. In both cases the matching lift discards the contact itself, freeing its other leg even if another incidence needs it.
4. Tentatively take the native owner for each matched terminal. These are distinct packing members. A conflict requires a kept contact on the mate $cT$, whose head $c$ is outside $A$. Such a contact must in fact be fresh and use a label of $M$. This leaves at most one forbidden leg at $T$. A selected terminal incidence under rule 2 would require the same label at $T$, which the matching forbids. This excludes rule 2 at every step of a conflict path at that vertex. A single kept contact can start paths at both endpoints of its label. The two sets of legs are disjoint.
5. At a fixed $T$ begin at the unique selected terminal whose mate is forbidden, if one exists. The selected alternate keeps the terminal and replaces its mate by $bT$ with $b\notin A$. It cannot hit any terminal or any ordinary leg. A hit on any selected mate, including one already vacated, gives a directed arc to that mate's terminal. Returning to an earlier terminal would make a cycle reachable from the start. Thus the path ends outside all selected mates. The new nonterminal legs are precisely the old mates of the later path vertices followed by this last leg. They are distinct, avoid the forbidden initial mate and avoid every unchanged owner. Nonselected owners impose no constraints. The alternates have pairwise distinct bases by the right endpoints of the matching. Each belongs to an active owner, so none equals a native inactive base anywhere. This last check handles even paths at different exterior vertices.
6. In a minimum bipartite vertex cover, replace each fresh vertex by its unique neighbor, discarding repeats. A selected head pays the spoke and causes **every** active leg at that head to be purchased out of the owner budget. This is why rule 1 works even for a contact on $M$ with one free leg. Rule 2 pays a terminal or the label. An omitted base is from an active owner at a selected head, so its original triangle and its triangle through $x$ are paid. Every other page has the same active head and either an active leg there, already paid, or a terminal covered under rule 3 because the base was omitted. These exhaust the triangles since both the head and exterior subgraphs are triangle-free. The total is at most $q+q$, including the empty case.

For clarity I would define a leg explicitly as any head–exterior edge, packed or free. I would also explain that the right endpoints of the matching prevent base collisions *between* different paths. The proof uses both points correctly.

## Positive stress test

I changed the cycle configuration to force three consecutive alternate choices. The nine owners in the code below give active heads $a,b,c$. The only alternates are $aeT,bfT,cjT$, so the directed graph at $T$ is $a\to b\to c$ with the last replacement using the free leg $jT$. Retaining $dTY$ blocks $dT$ and forces all three replacements when all alternate incidences are matched. A different selection can use $bTY$ via the terminal $bT$ together with $bLY$ via the head $b$, despite both contacts using $bY$. The first contact must then be replaced by $beT$.

I enumerated all incidence matchings, including nonmaximum ones, and every minimum cover after removal of fresh vertices. The code reconstructs triangles from edges and computes packing numbers by considering the two possibilities for each triangle. It checks that the listed incidences and owners account for all triangles of $F$. The fresh vertices are named $d,f,g,h$ in the code and are separate from the three active rows. Once the selected left vertices are fixed, precisely the right neighbors of unselected left vertices are needed for a minimum cover.

Run with Python 3.10 or later, assertions enabled. I used Python 3.13.5. Expected output is `896 2 3 64` followed by `64`. There are 896 matchings, two of size nine, a longest replacement sequence of three, 64 simultaneous selections of the two incidences just described, and 64 covers tested. The computed packing numbers for $`F,R_0,K,G`$ are $9,9,9,12$.

```sh
python3 -B - <<'PY'
from itertools import combinations
from functools import cache

def pairs(s):
    return frozenset("".join(e) for e in combinations(sorted(s),2))

def triangles(g):
    return {"".join(t) for t in combinations(sorted(set("".join(g))),3)
            if pairs(t) <= g}

def rank(g):
    fs = sorted(triangles(g))
    @cache
    def best(live):
        if not live:
            return 0
        t = live[0]
        return max(best(live[1:]), 1+best(tuple(
            s for s in live[1:] if not pairs(t) & pairs(s))))
    return best(tuple(fs))

owners = "adT beT cfT aeR bfY cjZ agS bhL ciN".split()
U = "abcdefghij"
M = set("TY PS LQ".split())
F = set().union(*(pairs(t) for t in owners)) | M | set("RS LY NZ Yd Pg Qh Tj".split())
K = (F-M) | {a+"x" for a in U}
G = K | M
assert [rank(g) for g in (F,F-M,K,G)] == [9,9,9,12]
inc = dict(a="RS",b="LY",c="NZ",d="TY",f="TY",g="PS",h="LQ")
native = dict(Ta="ad",Tb="be",Tc="cf")
alt = dict(Ta="ae",Tb="bf",Tc="cj")
D = list(inc.items()) + list(alt.items()) + [("Tb","TY")]
assert triangles(F) == {"".join(sorted(set(l+r))) for l,r in D} | {
    "".join(sorted(t)) for t in owners}

matches = full = longest = mixed = 0
for i in range(len(D)+1):
    for sel in combinations(D,i):
        if len(dict(sel)) != i or len({r for l,r in sel}) != i:
            continue
        matches += 1
        full += i == 9
        mixed += {("Tb","TY"),("b","LY")} <= set(sel)
        kept = [l+r for l,r in sel if l in inc]
        chosen = {l:native[l] for l,r in sel if l in native}
        forbidden = set().union(*(pairs(t) for t in kept))
        used = set()
        while any("T"+r[1] in forbidden for r in chosen.values()):
            l = next(l for l,r in chosen.items() if "T"+r[1] in forbidden)
            assert l not in used and (l,alt[l]) in sel
            used.add(l)
            forbidden = {"T"+alt[l][1]}
            del chosen[l]
        longest = max(longest,len(used))
        out = kept + ["T"+r for r in chosen.values()] + ["T"+alt[l] for l in used]
        assert len(out) == i and all(pairs(t)<=F for t in out)
        assert len(set().union(*(pairs(t) for t in out))) == 3*i
print(matches, full, longest, mixed)
tested = 0
for i in range(7):
    for ls in combinations(["a","b","c","Ta","Tb","Tc"],i):
        rs = {r for l,r in D if l not in ls}
        assert i+len(rs) >= 9
        if i+len(rs) > 9:
            continue
        buys = rs | {l+"x" if len(l)==1 else l for l in ls}
        for a,b,T in owners:
            buys.add(T+a if a in ls and T+a in {"Ra","Sa","Yb","Lb","Zc","Nc"}
                     else a+b)
        assert buys <= G and len(buys) <= 18
        assert all(pairs(t) & buys for t in triangles(G))
        tested += 1
print(tested)
PY
```

## Cycle check and snapshot identification

I separately checked the appended example. In $F$ each of six pairs away from $T$ shares a leg. At $T$, four triangles would require at least seven distinct legs since only one can use the label $TW$. There are just six. In $K$ retaining $aRS$ and all three bases at $a$ forces $xag$ and then $aeT$, blocking both pages on $ad$. The same obstruction at $b,c$ charges each selected ordinary contact to a distinct omitted base. This proves both upper bounds of nine. The ten incidences have distinct endpoints, and the sixteen listed edges cover all triangles of $G$. I reran the supplied checker. Its output agreed exactly with the saved output.

From this directory, with Python, curl, diff and shasum available, run

```sh
shasum -a 256 cycle.py cycle.txt
curl -fsSL https://raw.githubusercontent.com/pappa211/ai-math-experiments/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-29/B/transfer/question.md | shasum -a 256
python3 -B cycle.py | diff -u cycle.txt -
```

The first two hashes identify the reviewed drafts before editing the status, links and Markdown. The remaining hashes identify the checker, its output and the source question. The comparison should print no differences.

```text
b98741e44f06ffc19843265095d4478735e6ba1ae46ab65f10824b5eb0b2272f  initial draft
01e1cacdea495943779451c246085f4dfca74fa687bd36839a8bc706f098326a  extended draft
8144ff3ce3a4c9f1017e24f5bf0e5a6d74a4dda85994e04d94d93c0c520a98af  cycle.py
f3f1b38b8271f1c8a715d77cc482b7742b484a60b60975106ddaaa2db622516a  cycle.txt
dbdd3e4e094b93e900215d9ea00a8b3c047a9bf015037462102b513a66d52725  question.md
```
