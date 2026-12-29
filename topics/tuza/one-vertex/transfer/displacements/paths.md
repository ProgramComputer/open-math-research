# Routing alternate obligations to make every dropped base available

Partial theorem for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 29 December 2026 UTC. See the [independent agent-assisted review](review.md). No Lean or Rocq coverage.

## 1. Reduction to a graph on the heads

Use the [standing hypotheses](../heads/README.md), including the exceptional-tip restriction and paired-support exclusion. Let $F$ be finite and simple, $U$ its heads, $M$ a matching outside $U$, and $x$ a new vertex with neighborhood $U$. Suppose

$$
\nu(F)=\nu(F-M)=\nu((F-M)+xU)=q
$$

with a fixed packing of $q$ two-head triangles in $F-M$. An exposed owner has its tip incident to $M$. At each such owner require that at most one leg occurs in any ordinary contact. An ordinary contact has just one head and an exterior edge outside $M$. Write $a\to b$ if the owner $abR$ of $ab$ has an ordinary contact $aRS$. Require both of the following.

1. When $a\to h,c\to h$ have witnesses on different ordinary labels and $ac$ is a base, its owner is exposed with just $a,c$ as head neighbors of its tip.
2. When $abR,ahS,bhT$ are owners with $R,S$ exposed and $aRS$ ordinary, $aT$ is absent.

Triangle packing and covering use edges. All graphs and choices below are finite.

**Theorem 1.** One can construct a subgraph $H$ of $F[U]$ satisfying

$$
2\tau(F+xU)\le 4q+\tau(H)-2\nu(H).
$$

In particular $\tau(F+xU)\le 2q$ whenever every subgraph of $F[U]$ satisfies Tuza's inequality, including the application to a putative counterexample minimal by edge count among all graphs. In fact a defect $\tau(H)-2\nu(H)$ of one still suffices. No restriction on orientation, row size or deficiency is needed. This reduction leaves the unrestricted matching transfer open.

The obstacle was that a head triangle used in a packing could compete for its base with an alternate in the bipartite matching. We move the unpaid base along a path of alternates. At a displacement that can help the ordinary packing we continue the path, using a fresh ordinary witness. At the end we need a matching only for obligations whose displacement contributes nothing to that packing. We can now use **all** head edges dropped by the spoke cover in a simultaneous comparison. The smaller-graph reduction follows by adding the costs of two covers.

## 2. Initial procedure and invariants

Call ordinary contacts internal when both tips are exposed. From here on activity counts only internal contacts, and a witness always means an internal one. The one-leg hypothesis above still concerns all ordinary contacts.

Use [local designations](../local/local.md#2-how-to-choose-designations) and the [rank exchanges](../heads/REVIEW.md#2-rank-exchanges), with the [exceptional-tip observation](../heads/matching.md#2-local-conclusions-and-dropped-triangles). For clarity, a hard matching contact has two inactive legs on a label of $M$. Designate it if the label has not been designated, neither leg has a request and every idle incident owner has a request on its opposite leg. This blocks the owners meeting the designated contact. At each blocked owner its other leg is the remaining leg. A supported owner has a witness on an assigned ordinary label and issues a request for every alternate at its witness head. Thus $abR$ witnessed by $aRS$ requests $aT$ for each alternate $abT$ with $T\ne R$.

Assign each internal ordinary label with a contact meeting a blocked owner to one such contact, unless it already has an assignment. Support each blocked owner meeting an assigned contact by that contact if it lacks a witness. Keep every previous assignment, support and request. Repeat through closure whenever new designations are possible. Extra assigned contacts and supports at displaced owners will be introduced below. No other assignment is needed.

**Lemma 2.** The local payments remain valid after adding supports at unblocked exposed owners, provided every witness comes from an assigned contact and at most one contact is assigned per ordinary label. This includes paying all active legs at unblocked exposed owners in the spoke cover. Marks on the requesting sources resulting from the unexposed payments may now include these additional owners.

*Proof.* A witness and its source have the same rank exchanges whether the source is blocked or unblocked. In particular every requested leg is packed. No exposed receiving owner can have the opposite leg internally active. Opposite requests at one owner would need the same witness label but different witness heads, impossible under the assignment rule. At each use of the distinct-label restriction in these exchanges the receiving owner would have another head neighbor at its tip or the owner would be unexposed. Thus the first standing restriction suffices. A designated leg can never receive a request. It is free, has an active opposite leg or had an opposite request when designated.

Consequently [the two payments](../local/local.md#2-how-to-choose-designations) apply to the final unblocked owners. The spoke payment buys their active and requested legs and covers every undesignated matching contact using at most one allowance per owner. The base payment buys active legs and covers those matching contacts without needing to meet requests. The [unexposed procedure](../local/local.md#4-restricting-the-hypothesis-to-tips-on-the-matching) applies verbatim. Its uniqueness of a source for each missed contact at an end uses the witness exchange and base uniqueness, never blocked status. With $r$ misses it saves $r$ from the unexposed allowances in each cover, satisfies all external contacts and marks at most $2r$ requesting sources. We retain the bases of marked sources in the spoke cover. $\square$

A blocked owner without support is **unsupported**. There is at most one blocked owner per tip. All contacts meeting a blocked owner that are relevant to assignment were processed before using that owner as an unsupported target. Such an owner stays unsupported. Indeed, every internal label carrying a contact touching it already has a permanent assignment to a different contact. Adding supports to displaced owners cannot change that assignment.

**Lemma 3.** An internal ordinary label joining the tips of two unsupported blocked owners has no contact touching either of these owners. An ordinary contact between two remaining blocked legs supports both owners.

*Proof.* In the first case an assignment touching a blocked owner on this label would support one of the two owners. In the second case both owners already have their sole active leg in the contact. Thus the assignment has to be that very contact. Extra assignments made below on originally unassigned labels always join two tips with unsupported blocked owners already present. They cannot precede a new blocking at either tip. $\square$

## 3. The paths and the row lists

A permanent step chooses an open source $abR$, with witness at $a$, and a previously unused unsupported blocked target $afP$, whose remaining leg is $aP$. Require the alternate $abP$ and require $bP$ inactive. Base uniqueness gives $b\ne f$. Thus $bP$ is free or belongs to an unblocked exposed owner $bdP$. In the latter case we displace this owner. Its only possibly active leg is $dP$.

Use one list entry per blocked tip, initially its remaining leg. At each permanent target replace $aP$ by $dP$ for a displacement, or delete the entry in a free step. The ordinary row at $i$ has the listed legs at $i$ as vertices and the internal ordinary contacts between them as edges. A row is live if it has an edge. A permanent displacement must have an incident row edge on its newly listed leg. These edges will be preserved.

The paths start at supported blocked owners of live rows. A permanent step extends an open path by the displaced owner or closes it at a free incoming leg. Each owner has at most one outgoing step. The available sources are precisely

* supported blocked owners in live rows with no outgoing step, and
* displaced owners at the ends of permanent paths with no outgoing step.

They need not be unmarked. Every available source has a witness and uses the row of its active leg. The permanently displaced owners are unblocked at designated tips. All target tips are distinct. Thus every newly displaced owner is new and belongs to just one path. No path can close into a cycle.

**Lemma 4.** An unused unsupported target leg has no row neighbor in the current lists. Applying any set of steps at distinct such targets preserves all old row edges. Every new row edge can serve as an assigned witness for the displaced owners incident with it.

*Proof.* A remaining leg at another blocked owner cannot be a neighbor by Lemma 3. At a displaced vertex the tip also has an unsupported blocked owner, so the other part of Lemma 3 applies. Thus deleted entries were isolated. Consider a new edge joining a newly displaced leg at $P$ to an old remaining blocked leg at $Q$. An assigned contact touching a blocked owner on $PQ$ cannot touch the unsupported owner at $P$. The unique blocked owner at $Q$ has its only active leg in this row edge. Hence the contact on this edge already has the assignment. If instead both row legs come from displacements, the two blocked owners are unsupported. No preceding blocked assignment could use the label. A previous extra assignment on this label would require both tips to have been permanent targets already. This is impossible because one displacement is new. We may assign the new contact. Since each tip has at most one entry, there is never more than one row edge on a label. $\square$

### How to choose permanent steps

Start with no permanent steps. At each round first close the designation, support and request rules from Section 2. At this point construct the bipartite graph between the available sources and all unused unsupported targets, with an edge for each possible step satisfying the alternate and inactivity conditions. Choose a maximum matching. Treat all its steps as provisional and temporarily replace the corresponding list entries. Promote the following steps to permanent steps simultaneously.

1. Every free step.
2. Every step whose displaced leg is incident to any row edge of the temporary lists.

If none is promoted, stop and retain the matching as the final provisional matching. Otherwise discard all unpromoted choices and retain the promoted choices. For each newly displaced owner assign an incident row contact as justified by Lemma 4, support it and add its requests. Then start the next round.

Every new edge in the temporary lists survives promotion. Indeed every newly displaced leg incident to it causes promotion, and those discarded were isolated. The old rows retain every old edge by Lemma 4. New designations can only add entries at new tips. Thus all permanent displacements keep their support and live status. The assignment claims in Lemmas 3 and 4 hold inductively from the initial procedure. No new blocked owner can appear at an already designated tip. As each nonterminal round permanently uses a new target tip, termination follows by finiteness.

Write $p$ for the number of permanent steps, $g$ for the number of permanent free steps and $l$ for the size of the final provisional matching. There are no free provisional steps. Every provisional displacement is isolated in the temporary lists, so the row edges there are exactly those of the permanent lists. Write $k$ for the number of live rows and $m$ for the sum of their ordinary matching numbers. Put $D=h-w$ where $h$ is the number of blocked owners and $w$ the number of designated labels.

## 4. Spoke cover and the residual graph

Start with all bases, each designated label and the unblocked allowances of Lemma 2. This costs at most $2q-D-r$. Buy the $k$ live spokes, the active leg of every supported blocked owner of a live row and the original remaining leg at every permanent target. The last group costs $p$. The active legs of displaced owners are already covered by unblocked allowances.

Use a minimum bipartite vertex cover on the final provisional graph, of size $l$ by the matching theorem of König. Pay its right part by buying the indicated target legs. Keep all marked bases and all bases of sources in the left part. Drop the base of every available source except those prohibited by these two rules. In particular no source of a permanent step drops its base.

To check the count, let $N$ count supported blocked owners of live rows. If $f$ paths have at least one permanent step, then $N-f$ such blocked owners remain available. Of the $f$ paths, exactly $g$ end in a free step. All other paths contribute one additional available displaced owner. Thus there are $N-g$ available sources for the $N$ active-leg purchases. Left exceptions and target purchases in the provisional graph cost $l$ in total and marks cost at most $2r$. Before repairing head triangles, the cost is at most

$$
2q-D-r+k+p+g+l+2r.
$$

Here is the coverage check. Contacts between remaining blocked legs are on live rows and their legs are paid. All other internal ordinary contacts have a paid unblocked active leg. Matching and external contacts are covered by the designation and payment rules. On a dropped base the native triangle meets the paid active leg and the spoke triangle meets the bought spoke. For any alternate its requested leg is packed. It is paid at unexposed or unblocked owners by Lemma 2. At a blocked owner it must be the remaining leg. A supported owner is in this same live row and has its leg paid. At an unsupported permanent target we have paid the original leg. At an unused unsupported target an active opposite leg is paid by another, unblocked owner. For an inactive opposite leg the final bipartite graph includes the corresponding edge and the source base was dropped, so the right payment applies.

Define $H$ on $U$ by exactly the dropped bases at this point. The only triangles still missed are its triangles. Buy a triangle edge cover of $H$ at cost $\tau(H)$.

## 5. Base cover and simultaneous packing comparison

Keep every base, the designated labels and the base allowances of Lemma 2. Omit the allowances of the $p-g$ permanent and the $l$ provisional displaced owners. These owners are all distinct and at designated tips, so no undesignated matching payment is lost.

Any unpaid internal contact now must be between listed legs of the temporary lists. For a displaced owner the incoming leg was inactive, so only the new listed leg can matter. A removed target leg has no contact with another blocked leg by Lemma 3 and none with a displaced leg since the latter also lies at an unsupported target tip. Thus no removed leg occurs in an unpaid contact. The row graphs are triangle-free because an exterior triangle would increase $\nu(F)$. In each live row a vertex cover of size at most twice its matching number minus one suffices. Indeed the endpoints of a maximum matching cover all edges. For either endpoint pair one can omit an endpoint without unmatched neighbors, as two different unmatched neighbors give an augmentation and a common one gives a triangle. The total cost of the base cover is at most

$$
2q-D-r-p+g-l+2m-k.
$$

For the packing in $F$, use **only permanent steps**. Pack the designated contacts, the native triangles of all unblocked owners except the permanently displaced ones, and the alternate for every permanent step. These triangles have no repeated edge. Each alternate uses the original remaining leg of its own target and a free or released incoming leg there. Its base comes from a blocked root or a preceding displacement. Those bases are all distinct and unused by the retained natives. Thus this packing has size

$$
w+(q-h)-(p-g)+p=q-D+g.
$$

The permanent row lists still consist of free legs. In particular, when a displaced owner supplies the next step, that step uses the owner's base at another tip and leaves its listed leg free. Maximum ordinary row matchings supply another $m$ triangles with distinct ordinary labels, since there is at most one list entry at each tip.

Finally, every edge of $H$ is the base of an available owner. These owners are blocked or permanently displaced, and none supplied a permanent step. Thus all these head edges are free. Add a maximum triangle packing of $H$ to obtain

$$
g+m+\nu(H)\le D.
$$

The sum of the spoke and base cover estimates is bounded by

$$
4q-2D+2g+2m+\tau(H)\le 4q+\tau(H)-2\nu(H).
$$

Twice the optimum cover size is bounded by the same number, which proves the theorem. $\square$

## 6. Reproduction and examples

Use Python 3.10 or later, with assertions enabled and the [rank routine](../local/rebuild.py) in the indicated location. No third-party packages are needed. Run the following command in this directory.

~~~sh
python3 -B paths.py | diff -u paths.txt -
~~~

An empty difference reproduces the [recorded output](paths.txt). The [checker](paths.py) builds the graphs from native triangles and extra edges, enumerates all triangles, verifies the standing hypotheses and checks the three packing numbers by exact branching. For twelve seeded designation orders per example it constructs both covers and the simultaneous comparison packing, checking the inequalities and edge incidence directly. It prints distinct outcomes. The overlap and unexposed cancellation examples are adapted from [the local checks](../local/test_local.py). The head examples use [the shared-partner example](../heads/matching.md#6-a-graph-with-two-missed-triangles).

* The first graph has a three-step permanent path. At the first target $U$ the alternate $asU$ displaces $dsU$, whose active leg $dU$ now has an ordinary contact with $dV$. Its new request at $dK$ allows a further designation. The second alternate $dsK$ displaces $esK$ and the third alternate $esO$ displaces $fsO$. All three alternates enter the same comparison. Two variants check a free final step and a final provisional pair.
* In the joint promotion example the two new legs $dU,dV$ support one another. Neither step on its own supplies that row edge. This is why promotion tests the temporary lists after all matched steps together.
* In the final example the sole head triangle is $abd$. The only permanent alternate $idS$ displaces $adS$. The support on $aRS$ allows the terminal owner to drop its base $ad$, exposing $abd$. The comparison packs $idS$ and $abd$ together, reaching 25 triangles. The spoke and base covers have sizes 49 and 48. All three specified ranks are 25. This example checks the interaction that motivated the path construction.

These computations check specific graphs. The reduction for arbitrary size rests on the proofs above.
