# Independent review of the girth-five repair and dense sources

Agent-assisted review, 29 December 2026 UTC, for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343). I did not develop the proposed arguments. This is a mathematical and exposition review of partial results. There is no Lean or Rocq proof. I checked the local copies of `girth-five.md` (SHA-256 prefix `8cb5a37f13ef`), `dense.md` (`7e2761d94e1d`), `propagation.md` (`cf0dd8e5bf17`), `paths.md` (`050534e57881`) and `branches.md` (`78dbbe937475`). I compared the hypotheses to Theorem 1 in the local copy of `global-cut.md`. This review concerns correctness and scope.

**Verdict.** The girth-five repair and both localized versions pass. A direct ordinary contact at a singly marked front is allowed. Its choice must be included. The implication extends to all triangle-free subcubic head graphs. The example below shows a limitation of the proposed propagation rule for unrestricted triangle-free heads of degree four. Neither the full transfer nor Tuza's conjecture follows from these results.

## Scope and rank checks

Let $`F`$ be finite and simple, $`U`$ a set of heads, $`M`$ a matching on exterior vertices in $`F`$ and $`x`$ a new vertex adjacent exactly to $`U`$. Write $`K=(F-M)+xU`$, $`G=F+xU`$ and $`H=F[U]`$. Assume $`H`$ is triangle-free and

$$
\nu(F)=\nu(F-M)=\nu(K)=q.
$$

Fix a packing of size $`q`$ in $`F-M`$ with exactly two heads in each triangle. Any one such packing satisfying the relevant local criterion suffices. The claim is $`\tau(G)\le2q`$. No rank hypothesis on $`G`$ is used.

Every head edge belongs to a unique packed owner, since a missing base would give an additional triangle through $`x`$ in $`K`$. No wholly exterior triangle exists in $`F`$ and no contact has two free legs, by augmentation in $`F`$. Both legs of an ordinary contact are packed, since with just one occupied leg its owner could be replaced by that contact and the triangle through $`x`$ on its base in $`K`$. All partners of a given leg used by distinct ordinary contacts therefore occupy distinct owners at its head. Distinct contacts on a fixed leg have distinct labels.

## Exchanges and localization

For a label at row $`a`$, use a shortest propagation path from either starting leg of that label at $`a`$. It has distinct tips and avoids the other starting tip. Its owner bases and the partner base $`ah`$ are distinct. For each shift from an owner $`ab_iR_i`$ to $`ab_iR_{i+1}`$, a packed auxiliary leg at $`b_i`$ has owner $`b_id_iR_{i+1}`$. Base uniqueness gives $`d_i\ne a`$ and triangle-freeness gives $`d_i\notin N_H(a)`$. A repetition $`d_i=d_j`$ would give a four-cycle through $`a`$. With that cycle excluded, the auxiliary spoke replacements and $`xah`$ are disjoint. For length $`l`$ and $`m`$ auxiliary owners, the exchange removes $`l+m+1`$ owners and inserts $`l+m+2`$ triangles, provided the terminal row leg is available. The shifts use distinct target tips, and all needed legs are either free or released by the removals. This rules out a free terminal leg by the rank in $`K`$.

At terminal owner $`acT`$, suppose an opposite actual ordinary contact at $`cT`$ has a different label. Its length-zero exchange at $`c`$ uses only $`c`$ and its partner head. The exchange at $`a`$ uses heads at distance at most two from $`a`$. Neither side uses the edge $`ac`$ in its connecting paths, by base uniqueness. A common head would yield an $`a`$ to $`c`$ path of length at most three avoiding $`ac`$. Adding $`ac`$ gives a triangle or a four-cycle **through $`a`$**. Under their exclusion the two head sets are disjoint. Shared exterior vertices cannot create a coincident edge except at equal contact labels, already excluded. Releasing the common terminal owner once gives a net gain of $`1+1-1=1`$ in $`K`$. If both contacts are direct, both radii are one and triangle-freeness alone suffices.

Thus girth at least five suffices. More generally for the initial all-label propagation it suffices to exclude four-cycles through heads of ordinary contacts. The terminal row is always the starting row. There is no need to exclude a four-cycle at other heads. No step proves equality of two arbitrarily propagated opposite labels under these hypotheses.

For the sharper criterion in `dense.md`, first mark only the legs of at least two actual ordinary contacts and close forward. An initially marked leg $`aR`$ has no ordinary contact opposite, by the two-direct exchange. For an alternate $`abT`$ of $`abR`$, the row leg $`aT`$ is packed by the one-step free-terminal exchange. It has at most one auxiliary owner, so triangle-freeness suffices here. If $`RT`$ is one of the ordinary labels at $`aR`$, the alternate creates $`bRT`$, contradicting the other direct label at $`aR`$. Thus $`aR`$, its two partner legs and $`aT`$ lie on four distinct owners at $`a`$. This forces $`\deg_H(a)\ge4`$.

Every positive-length propagation of a mark starts at such a dense leg with an alternate. Under either stated dense-source criterion its row has no four-cycle. Each of the source's two distinct labels reaches every point of this propagation in the original all-label sense. The free-terminal proof applies. To rule out a direct opposite contact choose whichever source label differs from it. The exchange may take a shorter path from the other starting leg of that label. All vertices on that shorter path are in the same row, and need not be marked. Consequently every mark is packed, opposite a mark no direct ordinary contact occurs, and each unmarked owner has at most one direct ordinary label on both legs combined. There is no restriction on a head with no dense source that admits an alternate.

## Payments and the branch proof

Let $`s,t,d`$ count owners with zero, one and two marks. Use the full fixed closure. Omit individual contacts meeting a doubly marked owner. Every omitted contact is on its owner's unique possible matching label. A different contact on that same label can remain. Construct the incidence components from the retained choices, leaving all $`s`$ thin owners available. Keep that incidence structure through subsequent choice deletions.

I checked the following uses of the earlier argument.

1. A thin owner has at most one ordinary and at most one matching label. A component needing an extra purchase therefore has one more label than thin owners and every thin owner in it sees both kinds. Conflicts across a tree edge form a matching because the shared tip and the head specify each choice. The path lemma continues to work after choice deletion. A sink component of conflict-free choices is a path or singleton. If selection fails, the deepest failed subtree and its recursively forced children save one purchase. This uses only thin conflicts.
2. Only a slot front may carry a direct ordinary choice among non-thin legs. Several ordinary labels at that same front are allowed. No bound of one applies there. A back or free leg uses a matching label. Thus activations via backs have distinct tips. At an active tip in a different deficient tree the matching label is in the activating tree. A choice at that tip in the other tree must be ordinary. A thin owner there would connect the two trees by its matching incidence, a contradiction. This excludes such a thin incidence even before inactive fronts are paid. After their payment only the one active front can survive there, and its head specifies one contact **per given label**. This is the needed uniqueness. A front carrying multiple ordinary labels causes no problem.
3. The cyclic payment uses one edge per distinct forced endpoint label in the auxiliary multigraph. A cycle gives $`a+d'\ge r+h+u`$ for $`a`$ active slots, $`d'`$ such incidences, $`r`$ roots, $`h`$ heads and $`u`$ unprocessed witnesses. Switching at all $`h`$ heads and omitting the covered labels costs at most $`h+r+u-d'\le a`$ beyond the thin allowance, since a child omits its forced input. The argument counts a singleton endpoint label once. Acyclic components pay for all but one branch per root. Each selected slot finances one root or selected child. The other slots pay for their fronts. A paid parent front covers the input omitted by an unselected child, together with the already paid inactive fronts.
4. In a tree of the auxiliary multigraph a two-front constraint on distinct endpoint labels projects to a nonbacktracking walk, so its roots differ, and the fronts cannot coincide. A singleton witness has two distinct slots with a common head. Both tips exclude thin incidences before inactive deletion. Its isolated label has one surviving choice, so that witness cannot recur in another role. At a junction of implications the incoming and outgoing branches are complementary, hence the projected path cannot reverse there. Contrapositive closure and sink completion work unless a mandatory choice reaches a forbidden one, possibly at length zero. In that case adding the actual unary witnesses at the ends preserves nonbacktracking. Each visited branch contributes one parent chain. The resulting gains use distinct incidence trees. Each traversed slot loses one back and one front, and free legs cannot collide across their distinct matching labels. For $`p`$ visited roots with $`b`$ real branches and $`j`$ child gains, the total number of gains is $`p+j+(p-1)+b-2(p-1)=b+j+1`$. Delete $`b+j`$ slot owners and apply the gains. Every double owner stays in the original packing. Its base cannot be used by a contact, and neither leg occurs in the retained choices. This contradicts $`\nu(F)=q`$.
5. The resulting spoke set $`Y`$ costs part of the $`2(s+t)`$ ordinary branch budget. Reserve up to two further purchases for each double owner. With zero or one endpoint in $`Y`$ buy the matching label if present, together with the base or the selected leg respectively. With both endpoints in $`Y`$ buy both legs. This covers all omitted choices even when one meets two doubles. Every marked leg at every head in $`Y`$ is now paid. Each omitted base has a purchased spoke at a switched endpoint and a purchased native leg there. Every alternate has a paid leg at that same endpoint by full forward closure. This includes alternates linking a slot to a double and conversely. The total is at most $`2(s+t)+2d=2q`$.

For exposition, state explicitly that branch payments for slots and doubles are assembled before checking alternates. State also that uniqueness in the forced-label step is per surviving label, and not a restriction on how many ordinary contacts a marked front can have.

## Independent finite checks

Use Python 3.10 or later with assertions enabled. In this review directory run

~~~sh
python3 -B audit.py
~~~

I used Python 3.13.5. The checker reconstructs the graphs, enumerates triangles, and computes exact packing sizes by branching at a graph edge. It either omits every triangle at that edge or takes one and removes all conflicts. It separately checks the propagation closure and switch payments on the girth-five examples. It does not implement the full branch algorithm.

For the four variants of `double-test.py` I obtained the following tuples in order $`F,F-M,K,G`$.

| Variant | Ranks | Switch sets checked |
| --- | --- | --- |
| No matching | $`(10,10,10,10)`$ | 4 |
| Only $`aU`$ | $`(10,10,10,11)`$ | 4 |
| Only $`cU`$ | $`(10,10,10,11)`$ | 4 |
| Both new owners | $`(12,12,12,13)`$ | 4 |
| Mixed extension | $`(16,16,16,17)`$ | 8 |

In the first four rows I also ran the proposed checker, SHA-256 prefix `bf8d3ba75413`. Its computed ranks agree. In its two one-head variants `base|star` omits a pendant leg present in $`K`$. This does not affect triangles. For direct reproducibility construct $`K`$ from $`F-M`$ and assert all reported rank values. My checker uses the exact graphs.

For the mixed extension add owners $`gnT,goU,gpA,gqB`$ and edges $`nU,TA,TB`$ to the two-owner variant. The matching label $`TU`$ loses contacts $`aTU,cTU`$ at a double and retains $`gTU,nTU`$. The slot $`gnT`$ has direct ordinary contacts $`gTA,gTB`$ at its front and a matching contact at its back. This exercises the distinction between discarding a choice and discarding a whole label.

## Degree-four boundary

A four-cycle through a dense source with an alternate can invalidate the mark invariant. Take the six owners

$$
abR,\quad ahS,\quad aiQ,\quad acT,\quad bdT,\quad cdV
$$

and exactly the three additional edges $`RS,RQ,TV`$. Take $`M=\varnothing`$. The head graph has the four-cycle $`abdca`$ and leaves $`h,i`$. The dense leg $`aR`$ propagates to $`aT`$ via $`abT`$. The opposite $`cT`$ has an ordinary contact $`cTV`$.

Here is a direct rank check. In $`K`$ each triangle uses a base or is one of $`aRS,aRQ,cTV,dTV`$. At most one of the first pair and one of the last pair can occur. A chosen contact at $`a`$ with partner $`az`$ forces an omission among $`az,ab,ac`$. Indeed retaining all three forces $`xaz`$ and $`abT`$, blocking both options at $`ac`$. A chosen $`cTV`$ forces an omission among $`cd,ac`$, and $`dTV`$ among $`cd,bd`$. In each case the contact forces $`xcd`$ if $`cd`$ is retained, blocking the spoke option at the other base while the contact blocks its native triangle. The only way both contact groups could share a single omitted base is with $`cTV`$ and that omitted base $`ac`$. But $`abT`$ and $`xcd`$ would then block both options for $`bd`$. Thus every packing omits at least one base per contact and has size at most six. The owners give equality. The six bases and three exterior edges form a cover, so this is an obstruction to the marking rule alone.

The checker also tests a triangle-free subcubic four-cycle with a dense source and a degree-four four-cycle whose dense source has no alternate. Their ranks in $`F`$ and $`K`$ are respectively five and six. These tests illustrate the stated local hypotheses.
