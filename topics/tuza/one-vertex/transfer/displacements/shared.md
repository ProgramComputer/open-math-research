# Shared ordinary labels force a switch

Partial result for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. Independent agent-assisted review. No Lean or Rocq proof.

## 1. Purpose

The [two-cover argument](fund.md) applied the classification of opposite demands to a spanning support with globally distinct labels. Here one can take **all** ordinary contacts, even when arbitrarily many rows share an exterior edge. The new exchange needs minimum degree two in every active row. This is weaker than strict expansion, which is still needed for the classification in [Theorem 4](core.md#6-what-the-reduced-rows-rule-out).

Use the rank assumptions, native packing, active legs and one-leg condition of [Section 1](fund.md#1-purpose-and-statement). A row at $a$ has a vertex for each active $aR$ and an edge for each ordinary $aRS$. A vertex has a unique other head $b$ from its native owner $abR$. These other heads are distinct within a row. Every ordinary leg has such an owner by [exchange 1](../heads/REVIEW.md#2-rank-exchanges). Every ordinary $aRS$ at owners $abR,ahS$ excludes $bS,hR$ since either would activate a second leg of one of those owners.

Fix an idle native $acT$. In row $a$ take the edges $bh$ with at least one endpoint $b$ such that $bT$ exists, omitting the dirty edges with $bhT$ native. This defines $E_a$. Define $E_c$ analogously. No outside head in either row can be $a$ or $c$, by uniqueness of the base $ac$ and the inactivity of its owner. Every tip appearing in these edges differs from $T$ by uniqueness of $aT,cT$.

**Proposition 1.** If all active vertices in the two rows have degree at least two, every edge in $E_a$ intersects every edge in $E_c$. No label assumption is necessary.

The idea is to try moving an ordinary witness to another edge in its row. If the same outside head is already available at the old tip, the new witness can be used at no net packing cost. Failure forces a dirty neighbor on each side. Continuing one step further then creates a second pair of disjoint clean edges, so another pair of labels must agree. The two label agreements determine a short list of explicit augmentations.

## 2. Changing a witness

Assume $bh\in E_a$ and $dk\in E_c$ are disjoint, oriented so $bT,dT$ exist. If the labels differ, use [exchange 4](../heads/REVIEW.md#2-rank-exchanges). Its four-head distinctness is precisely the assumed disjointness, together with uniqueness within each base row. Thus both labels must be $RS$. Write the native owners as

$$
abR,\quad ahS,\quad cdP,\quad ckQ,\qquad \lbrace P,Q\rbrace =\lbrace R,S\rbrace .
$$

Let $aJ$ be another neighbor of $aR$ with owner $ajJ$. Then $j\notin\lbrace b,h\rbrace$. It cannot equal the outside head on $cR$, since this would activate both legs of that owner via $jRJ$ and $cRS$.

Suppose $j$ equals the outside head on $cS$. Perform exactly exchange 4, with the following change. Replace the intended ordinary $aRS$ by $aRJ$, and move the additional owner $ajJ$ to $ajS$. The new triangle $ajS$ uses its old base, the $aS$ released by $ahS$, and the $jS$ released by the owner on $cS$. The other contact $cRS$ does not need either of these last two legs. All other moves in the exchange use only the spokes and tip $T$. The change therefore repairs the repeated label while preserving the augmentation, including the branches with native $bkT$ or $dhT$.

Consequently $j$ lies outside $\lbrace b,h,d,k\rbrace$. If $bjT$ is not native, then $bj\in E_a$ is disjoint from $dk$ on a different label $RJ$. This is impossible. We have thus forced a native $bjT$. Reversing the roles of the rows gives another neighbor $cV$ of $cP$, on base $cy$, with $y$ outside the four heads and $dyT$ native. In particular $j\ne y$ by disjointness of the natives at $T$.

## 3. The second label agreement

Choose a second neighbor $aL$ of $aJ$, distinct from $aR$, on base $al$. The tip $L$ differs from $R,S,J$, since $L=S$ would create an exterior triangle $RJS$. The edge $jl$ is clean since $bjT$ already owns $jT$. It lies in $E_a$. Against $dk$, its label differs, forcing $l\in\lbrace d,k\rbrace$. Likewise a second neighbor $cW$ of $cV$, distinct from $cP$, has base $cr$ with $r\in\lbrace b,h\rbrace$ and $W\notin\lbrace R,S,V\rbrace$.

The clean edges $jl,yr$ are disjoint. Their labels must agree, giving $\lbrace J,L\rbrace =\lbrace V,W\rbrace$. Two configurations suffice.

**Case 1.** If $P=S$, then $V=J$ would create the exterior triangle $RSJ$. Hence $V=L,W=J$. Now $l\ne d$, since otherwise $dSL$ would activate both legs of $cdS$. Thus $l=k$, and the ordinary edge $SL$ permits a second switch. Delete the seven natives

$$
abR,\ ahS,\ cdS,\ ckR,\ acT,\ bjT,\ dyT
$$

and also $akL$. Insert the nine triangles

$$
aSL,\quad cRS,\quad akR,\quad abT,\quad cdT,\quad xah,\quad xck,\quad xbj,\quad xdy.
$$

Here $akR$ uses the released $aR,kR$. None of the four spokes share an endpoint other than $x$. All cited ordinary labels exist, since $SL$ came from the second neighbor of $cS$.

**Case 2.** If $P=R$, then $V=L$ would create $RJL$. Hence $V=J,W=L$.

Suppose $r=h$. Delete

$$
abR,\ ahS,\ cyJ,\ chL,\ ckS,\ acT,\ bjT,\ dyT
$$

and insert

$$
aRS,\quad cJL,\quad chS,\quad abT,\quad cyT,\quad xah,\quad xck,\quad xbj,\quad xdy.
$$

Here $chS$ uses the released $cS,hS$. This works for either value of $l$. By symmetry it also deals with $l=k$.

It remains that $r=b,l=d$. Delete

$$
abR,\ ahS,\ cdR,\ cyJ,\ adL,\ cbL,\ acT,\ dyT
$$

and insert

$$
aRS,\quad cRJ,\quad abL,\quad cdL,\quad adT,\quad cyT,\quad xah,\quad xcb,\quad xdy.
$$

The triangles $abL,cdL$ exchange the pairings of the four released legs at $L$. The native $bjT$ is unchanged.

In all cases each added triangle uses only released edges, distinct ordinary labels and fresh spokes, with no edge repeated. The gain of one in $(F-M)+xU$ contradicts its rank. This proves Proposition 1. $\square$

## 4. Consequence and check

**Corollary 2.** The conclusion of [Theorem 1](fund.md#1-purpose-and-statement) holds under the same rank, packing and one-leg assumptions whenever every nonempty independent set of active legs in a row has strictly more neighbors than members in that whole ordinary row. No distinct-label support needs to exist.

*Proof.* Apply [Lemma 3 and Theorem 4](core.md#6-what-the-reduced-rows-rule-out) directly to all ordinary rows. Lemma 3 needs no distinct-label assumption. In Theorem 4 use Proposition 1 to obtain cross-intersection. In its final packing assertions the two ordinary contacts used on the paired paths could in principle share a label. In fact $bh$ in row $a$ and $kb$ in row $c$ cannot have equal labels. The two occurrences of $b$ must be at distinct tips to avoid reusing the packed leg at $b$. If the labels agreed these tips would be adjacent by an ordinary label, activating the second leg at both owners. The extra contact on tip $T$ has a different label because $T$ appears in neither witness. Hence those packing assertions also hold. This proves all parts of Lemma 2 of the two-cover argument. All later uses of distinct labels for ordinary matchings follow from the constructed lists having at most one entry per tip. $\square$

The distinction is genuine. Two active rows can be supported on the same ordinary five-cycle, with disjoint outside heads. Then every row expands strictly, but no selection with minimum degree two can avoid repeated labels.

Run the [checker](shared.py) with Python 3.10 or later, assertions enabled. It needs [fund.py](fund.py) and its dependencies. An empty difference reproduces [the outcomes](shared.txt).

~~~sh
python3 -B shared.py | diff -u shared.txt -
~~~

The checker verifies the early switch for both alignments and all possible pairings at $T$ involving $bT,dT$. It also verifies all terminal augmentations and the three ranks in the five-cycle example. The general conclusion rests on the proof above.
