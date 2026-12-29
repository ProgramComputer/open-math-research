# Independent review of the displacement paths

Agent-assisted mathematical review of [the path argument](paths.md) for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC.

**Verdict.** Theorem 1 and Lemmas 2–4 pass for the stated class. I found one wording issue in Lemma 2, explained below. It does not affect the argument. This is a conditional reduction to a graph on the heads. Unrestricted matching transfer and Tuza's conjecture remain open. There is no Lean or Rocq check.

## Scope

I used a finite simple graph $F$, heads $U$, an exterior matching $M$, a new vertex $x$ adjacent precisely to $U$ and a fixed packing of $q$ triangles of $F-M$ with exactly two heads each. I checked the proof under

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q.
$$

The one-leg hypothesis at every exposed native owner counts **all** ordinary contacts, including those with unexposed partners. The arrow restriction likewise counts all ordinary contacts. Two arrows with a common end on different labels force the owner of an edge between their initial heads, if present, to have an exposed tip with just those two head neighbors. I also used the prohibition of $aT$ for owners $abR,ahS,bhT$ with $R,S$ exposed and $aRS$ ordinary. Only the designation and row calculations restrict activity to internal ordinary contacts. I used no orientation, matching or size hypothesis on the exceptional edges.

## Rechecking the exchanges and payments

I checked the [rank exchanges](../heads/REVIEW.md#2-rank-exchanges), the [exceptional-tip argument](../heads/matching.md#2-local-conclusions-and-dropped-triangles) and the [two local payments](../local/local.md#2-how-to-choose-designations) including the [unexposed cases](../local/local.md#4-restricting-the-hypothesis-to-tips-on-the-matching).

Every head edge is packed, since otherwise a triangle through $x$ augments the packing without $M$. An exterior triangle or a contact without packed legs augments in $F$. For an ordinary contact with one packed leg, its owner can move to its spoke triangle and release that leg, giving an augmentation without $M$. Thus every ordinary contact has both legs packed.

For a witness $aRS$ at $abR$ let its partner be $ahS$ and let $abT$ be an alternate. Its tip differs from $R$ and from $S$, since $T=S$ would give $bRS$ as well. The following checks use the rank with spokes.

1. If $aT$ were free, the two owners could be replaced by $aRS,xah,abT$. An owner $bjT$ of $bT$ could move to $xbj$. Base uniqueness excludes $j=a$ and paired supports exclude $j=h$.
2. For a receiving owner $acT$, the extra head $b$ at $T$ rules out the exceptional-tip alternative. If $cTV$ is ordinary with partner $cdV$, then $d$ avoids $b,h$ by the distinct labels $TV,RS$. It avoids $a$ by base uniqueness. The four owners can give $aRS,xah,abT,cTV,xcd$ unless the owner of $bT$ conflicts with a spoke. Its second head avoids $a,c,h$ by packed legs and paired supports, so this conflict forces $dbT$. Now $dTV$ activates both legs of $cdV$ and $V$ must be unexposed. For fixed $cTV$, the native owners at $cV$ and $dT$ determine $d$ and $b$, then the base $ab$ determines the requesting source. This holds for displaced sources too.
3. Opposite requests at $acT$ from $abR,cdP$ with partners $ahS,ckQ$ on distinct labels give four distinct outside heads $b,h,d,k$. Indeed each cross equality would force $acT$ exceptional. Replacing those four owners and $acT$ by both witnesses, $abT,cdT,xah,xck$ gains one. Move any owners of $bT,dT$ to their spokes, counting a common owner once. Distinct such owners have disjoint heads by packedness at $T$. Paired supports exclude $bhT,dkT$. The possible cross conflicts are $bkT,dhT$. With $bkT$ remove that owner too and use both witnesses, $abT,ckT,xah,xcd,xbk$. This needs no $dT$, even if $dhT$ occurs. With $dhT$ alone interchange the roles. Hence opposite requests require one label, but their two heads cannot both have its unique assignment.
4. At an unexposed owner with contacts on both legs on different labels, the two partners have distinct outside heads by the first restriction. Both contacts and the two partner spoke triangles replace the three owners, a contradiction. Thus such an owner without requests can pay a common label, or a single leg if only one leg has contacts.

These moves use only exposed sources with internal witnesses, regardless of blocked status. A hard designation uses no active or requested leg. Later requests cannot hit a free leg, an inactive leg with an active opposite, or a leg with a prior opposite request. This proves persistence at the designation. For an uncovered undesignated matching contact after paying active and requested legs, closure supplies an incident idle owner without requests. Its allowance pays the whole label. For the base cover each undesignated label with a hard contact has an idle owner, since otherwise that contact could never receive a request and would stay eligible. Distinct labels have disjoint tips.

**Wording in Lemma 2.** Read “without meeting requests” as “without needing to meet requests.” Active payments can happen to satisfy requests. In the active-request test with $q=15$, the source $asA$ requests $aU$ through $asU$. The leg $aU$ belongs to an unblocked owner and is active through $aUV$.

If the unexposed payments miss $cTV$ at $acT$, that owner has paid its requested $aT$. Step 2 forces the partner $cdV$ unexposed, hence also paying a requested opposite leg. The reverse argument forces $aTV$. Both owners therefore have contacts on both legs on one label by step 4. Each can miss only this one contact. Replacing their two allowances by the label preserves all external contacts. Step 2 gives at most two requesting sources to mark per missed contact. Charging $r$ labels against $2r$ allowances in each cover is valid even when some other purchases coincide. Marks only prevent dropping bases, so a marked owner can have an outgoing step.

## Paths, simultaneous promotions and termination

I checked the following induction at the end of each closure and after promotion.

* A designated tip cannot acquire another blocking because $M$ is a matching and each label receives just one designation. A previously unsupported blocked owner stays unsupported. Every internal label touching it already has an unchanged assignment elsewhere. A displaced owner lies at a designated tip, with a different blocked owner there.
* A label between two unsupported blocked tips cannot have a contact touching either blocked owner. A blocked assignment would support one of them. Conversely a row contact between two remaining blocked legs must be the assigned contact because its active head is forced at either tip. Extra assignments are made only between already blocked unsupported tips and never change those conclusions.
* A deleted target leg has no old row neighbor. A blocked neighbor would support the target. A displaced neighbor would put the contact between two unsupported blocked tips. A new edge from a displacement to a remaining blocked leg already has its assignment, since only the latter blocked end could have supplied it. Between two displacements neither blocked end could have supplied an assignment, and an earlier extra assignment would have needed **both** ends to be earlier targets. One displacement is new. The label can therefore be assigned, and one list entry per tip makes the assignment unambiguous.
* Every new edge survives simultaneous promotion because every new endpoint incident with it is promoted. Restoring discarded targets cannot introduce further edges, by the same isolation argument, including against promoted displacements. Later designations add new tips. Hence the active rows of all earlier sources and the witnesses of permanent displacements persist. At termination the temporary and permanent edge sets coincide, since every remaining provisional displacement is isolated.

An outgoing alternate uses a new unsupported target. Its incoming leg differs from the blocked designated leg by base uniqueness. A displaced owner is unblocked and new because each target tip is used just once permanently. Paths cannot cycle. Each nonterminal round consumes a target, and within a round every designation consumes a matching label. This proves finite termination. If $N$ supported blocked owners are in live rows, there are exactly $N-g$ available sources. Equivalently, start with $N$ roots, add $p-g$ distinct permanent displacements and subtract the $p$ different outgoing sources. No provisional step changes that count.

## The two covers and the common comparison

Write $D=h-w$ for blocked owners minus designations. The bases, designated labels and unblocked allowances initially cost at most $2q-D-r$. The spoke cover adds $k$ spokes, $N$ active blocked legs and $p$ original target legs. The final bipartite vertex cover has size $l$ and spends its left part on retentions and its right part on legs. At most $2r$ marks cause further retentions. Subtracting the $N-g$ available bases gives

$$
C_{\mathrm{spoke}}\le 2q-D+r+k+p+g+l+\tau(H).
$$

On a dropped base the native and spoke triangles meet the paid active leg and spoke. Every alternate requests a packed leg. An unexposed cancellation would mark its source, which is excluded from the dropped set. An unblocked exposed receiver pays the request. At a blocked receiver the requested leg is the remaining leg, hence paid if supported in the live row or already a permanent target. At an unused unsupported target an active incoming leg is paid by its unblocked owner. An inactive one gives an edge of the final bipartite graph, forcing the right purchase because the source drops its base. Internal contacts have an unblocked payment or are between supported blocked legs in a live row. Matching and external contacts have their own payments. Exactly the triangles on dropped head edges remain.

For the base cover the $p-g+l$ displaced allowances can all be omitted since the distinct owners are at designated tips. The incoming leg was inactive. A removed target leg has no blocked partner and no displaced partner in an unpaid contact by the unsupported-tip argument. All remaining unpaid contacts are in the temporary row graphs. A row triangle would be an exterior triangle in $F$. On any one matched edge in a nonempty row, some endpoint has no unmatched neighbor, since two distinct such neighbors give an augmentation and a common one gives a triangle. Omitting that single endpoint from the matched-vertex cover saves one per live row. Thus

$$
C_{\mathrm{base}}\le 2q-D-r-p+g-l+2m-k.
$$

The comparison keeps the **provisionally displaced natives**. It uses only permanent alternates. Each uses the base of a blocked root or a permanently displaced owner that supplied an outgoing step. Its two legs are at its own fresh target, outside the designation and the retained natives. The count is $w+(q-h)-(p-g)+p=q-D+g$. The permanent lists have free legs even at an internal path vertex, because its outgoing alternate uses its base at a different tip. Row matchings give $m$ further contacts with distinct ordinary labels. Every edge of $H$ belongs to an available owner with no permanent outgoing step. Neither a retained native nor any alternate or contact uses that edge. A packing of $H$ therefore fits simultaneously, giving $g+m+\nu(H)\le D$.

Adding the covers cancels $r,k,p,l$ and yields the claimed $2\tau(F+xU)\le4q+\tau(H)-2\nu(H)$. Integrality permits a defect of one. In an application to an edge-minimal counterexample $F+xU$ with nonempty $U$, the graph $H$ has strictly fewer edges. Empty $U$ is vacuous because the stipulated packing then forces $q=0$ and $F$ has no triangle.

## Reproduction and adversarial examples

I used Python 3.13.5 with assertions enabled. The [independent checker](audit.py) needs only Python 3.10 or later. It enumerates triples of vertices, checks the native packing and hypotheses, and computes the three ranks by branching on a shared graph edge. A packing either uses no triangle on that edge or uses exactly one. Triangle components with disjoint edge sets can be solved separately. The checker imports no code from the proposal.

Run these commands from this review directory in Bash. The second and third commands also require the example checker here and the rank routine in the sibling local directory.

~~~sh
set -euo pipefail
python3 -B audit.py | diff -u audit.txt -
python3 -B paths.py | diff -u paths.txt -
PYTHONPATH=. python3 -B - <<'PY' | diff -u stress.txt -
from audit import CASES
from paths import check
for name, case in list(CASES.items())[8:]:
    check(name, *case, tries=128)
PY
~~~

All differences were empty. The [independent results](audit.txt) confirm all three ranks for the eight supplied graphs and six further graphs. The supplied checker passed the original 96 seeded runs and [768 further runs](stress.txt). The runs sample choices. They do not establish the general theorem.

* The two mark variants have ranks 29 and 34. In runs with the missed contact $cYZ$, the sources $pfK$ and $dsU$ are marked. The latter is permanently displaced by $asU$. In the larger variant it also supplies $ds0$. Keeping its base in the spoke cover does not obstruct this packing.
* In the rank-30 provisional example extend the final graph of the proposal by natives $al0,do0,lt2,tq3,eq1$, ordinary label $23$ and matching labels $02,13$. Digits name new tips. The permanent alternate $idS$ displaces $adS$. Its proposed successor $ad0$ displaces $do0$ with no row neighbor and remains provisional. Including $ad0$ with $abd$ would incorrectly use $ad$ twice. The independent checker verifies both minimum bipartite cover choices directly from the graph. Buying $a0$ leaves $abd$ in $H$, with comparison size 29 and cover sizes 58 and 56. Retaining $ad$ leaves no head triangle, with comparison size 28 and cover sizes 57 and 56. Both comparisons keep $do0$.
* Two further variants turn that last step into a free step or a permanent displacement. The base $ad$ then stays out of $H$ in both cases.
