# Independent review of Tuza bounds for a fan of packed triangles

24 December 2026. Independent agent-assisted mathematical review by OpenAI Codex. I did not develop these arguments. This review was not blind. I checked the three written proofs, their stated dependencies and the scope of their conclusions. There is no Lean or Rocq verification.

**Verdict.** Mathematical pass for all three restricted theorems and for the sufficient budget tests below. I found no substantive gap. The wording about the order of page selection and base purchases in `centers.md` should be corrected before use. These results leave the unrestricted conjecture open, including the general case where the exceptional owners have a common vertex but the remaining units have arbitrary intersections.

## Claim and sources

For a finite simple graph $G$, let $\nu(G)$ be the greatest number of pairwise edge-disjoint triangles. Let $\tau(G)$ be the least number of graph edges meeting every triangle. Zsolt Tuza's [1990 paper, *A conjecture on triangles of graphs*](https://doi.org/10.1007/BF01787705), *Graphs and Combinatorics* 6, 373–380, asks in its abstract whether $\nu(G)\le k$ implies $\tau(G)\le 2k$. Substituting $k=\nu(G)$ gives the target of these proofs. The converse follows by monotonicity. I checked the [article abstract reproduced on ResearchGate](https://www.researchgate.net/publication/226919344_A_conjecture_on_triangles_of_graphs) against the repository's source record. The publisher page returned HTTP 502 for me. I did not check the proceedings of the 1981 Eger meeting, published in 1984.

I verified both supplied source files against the pinned GitHub texts by SHA-256. I checked [AI Math Experiments, Theorem B.P.1](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-1-26-synthesis/main.md#L3148-L3210) as cited in the drafts. It requires a common vertex of **all** packed faces and supplies a restricted choice of cover edges. The present arguments use the two-page exchange but allow other packed faces in units. They do not claim that stronger restriction on the cover edges. The separate [one-apex result](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/coordinator_pk_block_extension.md#L5-L11) assumes clique components after deletion of a vertex. Deleting the edges of a packed fan can also remove the bases of books that would survive vertex deletion. I make no priority claim.

## Dependencies — pass

I read the [packing-unit proofs at commit eaca25f](https://github.com/ProgramComputer/open-math-research/tree/eaca25f330c8a677417ced628ac30123bace7e93/topics/tuza/connections/packing-units). For the present results only the following parts are needed.

* In `units.md`, unused edges are triangle-free by maximum cardinality. Different possible four-clique units on one owner, or one four-clique and one five-clique, give alternatives with distinct bases and tips. The same holds for two five-cliques whose second owners meet the first at different vertices. For two distinct five-cliques with the same meeting vertex, the displayed four-for-three exchange uses twelve distinct edges. This proves uniqueness. Shared unit edges are then unused, and units have at most two vertices in common.
* For a residual triangle outside all units, each unit carrying one of its packed edges carries just one triangle edge. Any overlap of two such units meets both prescribed edges. Orienting the overlaps on at most three units with outdegree at most one permits each to avoid its prescribed edge and its outgoing overlap. This frees the whole triangle at unchanged packing size, a contradiction.
* In `path.md`, a residual edge joining private vertices of two units with a common edge would create a residual triangle outside one of them on a packed edge. This is impossible by the preceding conclusions. I checked the tip argument separately. For adjacent tips, the unit on the common terminal and both tips can avoid both prescribed spokes. If the two remaining spoke units overlap, the private-vertex rule forces one to contain the other tip. If only one does, an extra overlap of the third pair would contradict the same rule. For nonadjacent tips the possible conflicts form a path unless the two outer units share an edge. In that event an endpoint of the shared edge gives a new page with adjacent tips, reducing to the first case. This proves the single-base or single-tip alternative. The proof need not free an arbitrarily prescribed pair of paths.
* The four additional payments in `two.md` use only the tip alternative and the cross edges in the residual graph. No hypothesis of minimal failure, equality, or a sealed matching is used for these payments.

## Classified residual — pass

Here only the faces of the deleted subfamily of a maximum packing have to contain $v$. They need not be exceptional. The remaining packing is maximum in the residual graph $R$ because the removed triangles can be appended to any packing there. Different triangle components have disjoint edge sets. Inside a four-clique the maximum is one triangle. Inside a five-clique it is two, since packing three would leave an edge whose endpoints have odd residual degree. For each prescribed incident pair there exists a maximum packing avoiding it. A minimum cover is obtained from the edges within the parts of a balanced split.

Every residual clique meets each deleted triangle in at most one vertex, even if it contains $v$. For two pages on different edges of a deleted triangle, with distinct tips and all four other edges in $R$, any such clique would have to avoid at most two incident edges. This gives the required augmentation. It also explains the use of the tip lemma in the overlapping cases.

After the initial purchases, any uncovered restored triangle must be $vac$ on distinct retained bases $ab,cd$. If $bd$ exists, the chosen tips cannot both lie on the opposite base after reciprocal choices are removed. A page with exterior tip, together with $vac,vbd$, imposes at most two incident edges per residual clique and augments. Thus $bd$ is absent. For equal tips $x=y$ the residual triangle $acx$ gives the required clique. For distinct tips the path $b,x,a,c,y,d$ gives an augmentation unless a clique meets both pages in edges. A clique containing $b,c,x,y$ would share $cx$ with the residual triangle $acx$, forcing the missing base $ab$ in $R$. The symmetric case is excluded by $acy$. Only the desired clique containing $a,c,x,y$ is left.

The separating example works. Each copy contributes one triangle from each four-clique and at most one triangle on the common base of its book. These three triangles can be packed, and no vertex belongs to the two disjoint four-cliques. The two-page books avoiding $v$ in different copies are vertex-disjoint induced diamonds. More copies than deleted vertices guarantee one survives. This distinguishes the hypotheses from the cited vertex-deletion criteria.

## Overlapping units with one shared edge each — pass

Here all exceptional faces of the fixed maximum packing must contain $v$. A relevant unit meets an endpoint of a base with an old page. The restriction on distinct shared edges applies among relevant units only. A group with $s$ relevant units sharing one edge saves $s-1$ payments on that edge. A chosen page edge and an unpaid cross cannot be shared between relevant units, since every such shared edge is bought. In a group they must cross its split. No residual edge needed in the cross exchanges occurs in an irrelevant unit, and repacking cannot disturb its owners.

If $bd$ exists, the proposed assignments are $ac,bd,ax,bx$ after relabeling. Only $bd$ may be shared. If it is shared, units through it avoid it and any additional crossing assignment. If it is unique, a unit with this assignment may need its shared edge. A separate unit in that group cannot need it for $ac,ax$. Indeed $a$ would then be shared, since otherwise $c,x$ would be the shared pair and the spoke to $c$ would have been bought. A group through $a$ has no member containing $b$. Thus each group needs at most one user of its common edge. The augmentation excludes $bd$.

In the remaining exchange at most one unit needs two incident assignments unless a unit sees both pages. In the latter case $b,c,x,y$ would force another relevant unit through $cx$ by the triangle $acx$. Its shared edge causes the purchase of $vc$. The symmetric case forces $va$. If a grouped unit contains $a,c,x,y$, the split makes a shared cross endpoint and the private endpoint's tip the shared pair. Again the cross is paid. An equal-tip triangle has three unbought edges and cannot cross a binary split. An isolated unit therefore contains the unpaid cross and its tips.

The overlap theorem includes the classified case even if the fan deleted there contained nonexceptional owners. Each undeleted owner is in a residual clique unit by maximal cardinality in that component. Those cliques are also units for the original packing. By uniqueness any further unit contains only deleted owners, hence contains $v$. It cannot contain an endpoint of an exceptional base because the spoke to that endpoint is packed by an exceptional owner. Consequently all relevant units lie among the edge-disjoint residual cliques.

**Savings for the final two owners — pass.** Even without a common vertex, after fully paying $r-2$ exceptional owners, apply the four-payment construction to $R$ plus the last two owners. A cross counts as available here only if its third edge lies in the original $R$. Other crosses have already been met. A missing cross gives two complementary spokes, and a full square gives two tips on each opposite base, forcing all pages onto those bases. Thus the construction is independent of the earlier unit covers. For $r\ge 2$, saving $r-2$ payments on these covers suffices by the displayed arithmetic. For $r=3$ one shared edge gives the saving. If there is no shared edge, use the classified theorem **with** the common-vertex hypothesis. This gives the stated three-owner corollary, without extending it to three arbitrary owners.

## Deferred center covers — pass

The common vertex is required for all exceptional owners. After the indicated pruning, centers must be pairwise edge-disjoint. Each leaf shares exactly one distinct edge with other remaining units. For the version with no extra budget test every shared edge must belong to at least two leaves. The later budget tests replace this last hypothesis only.

**Pruning.** If a unit meets just one active endpoint $p$, its base partner $p'$ cannot occur there. Two possible tips $x,y$ in the unit force the triangle $p'xy$ in a different unit. Thus $xy$ is unused. All possible tips are pairwise joined by unused edges, so there are at most two. In a four-clique two packed edges $px,py$ would force $xy$ packed. In a five-clique any two edges fit a minimum cover. The discarded unit therefore pays every packed page edge that could otherwise need repacking. The set of active endpoints only shrinks. A discarded unit can never contain a cross on two endpoints that remain active. Its original packing stays compatible with all changes because all shared edges were unused.

**Direct two-page exchange.** Take distinct tips outside the four base endpoints. I write $F$ for a leaf with assignments $ac,ax$ when no unit has assignments from both pages. If $a$ is shared, no neighbor through that shared edge contains $b$. The vertices $c,x$ are private to $F$. An adjacent unit containing $y$ would force $y$ shared by the edge $cy$. Then $F$ itself sees both pages, a contradiction. Thus the neighbors stay unchanged. If $a$ is private, the shared edge is $cx$. This case is excluded by the initial spoke charges of the main theorem. Under the cheaper test, a neighbor contains $c$ and cannot contain $d$. At most one of $bx,cy$ occurs there because no unit sees both pages. It is incident to $cx$ and can be avoided together with $cx$. No other leaf has two assignments. In either treatment the repacking works.

If a unit sees both pages, the endpoint choices $b,c$ and $a,d$ are excluded by the stated charges. The pair $a,c$ gives the desired center, since a leaf would force a spoke purchase. Equal tips again give a triangle with three unbought edges, necessarily in a center. The pair $b,d$ forces a second cross, as does a tip on the opposite base. In the latter case the other tip is exterior since reciprocal choices have already been broken.

**Two disjoint crosses.** For assignments $ac,bd,ax,bx$, only $bd$ might be already paid. If it is common to several units, all those units avoid it and any assignment $bx$ there. Every other leaf with one assignment avoids its own shared edge. A leaf with $ac,ax$ can again use its shared edge. When $a$ is shared, the neighbors have no assignment. When $a$ is private, they can have at most $bx$, incident to $cx$.

If $bd$ lies in exactly one remaining unit and that unit is a leaf $L$, let $e$ be its shared edge. If a neighboring center $Q$ lacks $ac$, any assignment $bx$ is incident to $e$ through $b$. For $ax$, the endpoints $a,b$ are private to opposite units and $bx$ forces $x$ shared. Hence $Q$ can avoid the single assignment and $e$. If $Q$ contains $ac$, all four base endpoints are private on their respective sides. A tip $y=b$ gives a forbidden private-to-private edge $cb$. Otherwise the unit on $b,d,x,y$ has to be $L$ by uniqueness on $bd$. The edges $ax,cy$ force $x,y$ on $e$, giving the required center. If $bd$ is unique to a center or lies in no unit, there is no extra leaf demand.

The remote-page refinement also handles a center assigned $bx$ adjacent to both $F$ on $cx$ and $L$ on another edge $e$. The proof's three-edge path in a five-clique works. The complement of a four-cycle in a five-clique is two triangles through the fifth vertex. There is a shorter argument. Since $b$ lies in $Q$ and $L$, it is on $e$. The leaf $L$ cannot contain $x$ because $bx$ would be a paid shared edge. Nor does it contain $a,c$ by the missing bases. Its sole assignment $bd$ meets $e$ at $b$, so it avoids both. Then $Q$ only needs to avoid $bx,cx$.

## Payment counts and refinements — pass

* After buying each required base, a reciprocal pair spends both of its remaining payments on the omitted base's spokes. At a fixed tip $x$ at most one retained base could have financed such an omission, since at most one base contains $x$. Then $vx$ was paid already. Otherwise the $d_x$ retained bases choosing $x$ spend at most one payment on $vx$. At least $d_x-1$ payments remain. If $vx$ does not exist, no omission could have used a payment here and all $d_x$ remain.
* Each shared edge has a preliminary charge of at most one extra spoke. Two or more leaves already paying the edge save at least one payment. When fewer leaf payments are available, the refined rule needs a charge on $cx$ only when a chosen page at $x$ meets a leaf there and the other chosen page uses $cy$ in a unit there. For the obstruction with both pages in one leaf, the assigned edges $ax,cy$ lie in that leaf. For the obstruction with endpoints $b,c$, the first page has edges $bx,ax$ in two different units on $cx$, at least one a leaf. The edge $cy$ lies in the first unit. The case with $a,d$ is symmetric. The direct and two-cross checks above justify omitting the charge in other cases.
* Count $m_x$ once per distinct shared edge at $x$ that needs a charge. Assign each such charge a chosen page edge in a leaf there. Different shared edges require different leaves. The chosen page edge cannot lie in two remaining units since shared edges were already paid. It cannot be counted among the $u_x$ chosen page edges in centers either. Thus $m_x+u_x\le 2d_x$.
* In the final family of edge-disjoint cliques, any endpoint of an unpaid cross has its chosen tip in the same clique. Such a tip cannot be an unpaid endpoint, because its spoke is absent or paid. A clique $Q$ needing more than $|Q|-2$ endpoints therefore has exactly $|Q|-1$, all pointing to its unique remaining vertex $x$. Buy a spoke to any one of those endpoints. The rest fit a single part of a balanced split. Distinct overloaded cliques at $x$ use disjoint endpoint sets, each of size at least three. This gives at most $\lfloor 2d_x/3\rfloor\le d_x-1$ such purchases per retained tip. For centers the stronger bound is $\lfloor u_x/3\rfloor$, and no overload at $x$ is possible if $d_x\le2$ because one clique cannot contain both endpoints of a base.
* This proves the displayed sufficient budget in `centers.md`. Counting later savings on center covers is valid for the actual choices. Once required crosses are fixed, different center covers have disjoint edge sets. Each edge that was already paid saves exactly one new purchase, even if it was bought repeatedly before this step. This is a sufficient criterion. No universal feasibility assertion follows.

## Wording and integration

1. In `centers.md`, line 21, choose the old page **before** buying its base, as in `overlap.md`. Read “unpaid” as referring to the initial clique purchases. Once a base is bought every old page on it is covered. The two residual page edges remain unpaid, which is the property the proof needs.
2. Line 62 should point to “Paying all remaining crosses” in `overlap.md`. Its last paragraph now concerns three owners. At line 83 the two indispensable cases both have $cy$ **present** in a unit through $cx$. Stating this directly avoids an ambiguous reference to “this property.”
3. In `overlap.md` the three-owner heading should say that the common vertex is still assumed for the no-savings case. In the four-payment construction use only crosses whose third edge is in $R$. Update scratch-directory links to the installed unit, path and two-owner notes when moving the drafts.
4. “A maximum packing avoids any two incident edges” means that for each prescribed pair there exists a suitable maximum packing. The choice depends on the pair. I recommend stating this quantifier explicitly.

## Reproduction and limits

The mathematical arguments above do not rely on finite enumeration. I used Python 3.13.5 and Apple Clang 21.0.0 with assertions enabled. In the packing-unit directory of the pinned revision I ran the equivalent of

```sh
python3 -B check.py
c++ -O3 -std=c++17 seven.cpp -o /tmp/tuza-unit-check
/tmp/tuza-unit-check
```

The six-vertex test counted 58,769 maximum packings, 5,520 with units and 180 with overlapping units. The seven-vertex test counted 5,280,001 maximum packings, 527,800 with units and 23,940 with overlaps. Of 525,735 residual graph and triple cases with two paths, 1,260 had a failing choice, and none lacked a successful choice. I inspected the enumeration and the assertions. These are tests of the dependencies.

From the directory containing the review, with the local draft and audit directories unchanged, I ran

```sh
python3 -B apex/split.py
python3 -B apex-audit/covers.py
python3 -B apex-audit/exchanges.py
```

* `split.py` found 98 failed split instances for order four and 2,092 for order five, both with minimum total list length five. I reproduced these counts independently in `covers.py` by testing bipartite directed choices. This script concerns an auxiliary split condition. Its failures are neither graph counterexamples nor a required premise.
* `covers.py` enumerates actual minimum clique covers, checks 643 cases of paying packed page edges at a single active endpoint, 1,499 final endpoint and cross choices, and 148,390 tip and reciprocal-omission choices for one to five bases with two exterior tip labels, one lacking a spoke. All assertions passed.
* `exchanges.py` searches for simultaneous packings directly, using sets of shared edges occupied so far. It treats an isolated center, a center with up to two leaves, and two or three leaves on a single edge without a center. It places the five or six named vertices inside or outside the component, identifying permutations within identical clique memberships. Across 28 shapes and 542,257 placements, all 43,365 nonempty local demands tested were feasible. These comprised 32,411 direct two-page cases, 6,908 opposite-tip cases and 4,046 cases with a unit on the opposite endpoints and both tips. Some local data may not extend to a maximum packing of a graph. The test makes no completeness claim for larger systems.

The reviewed draft SHA-256 digests were

```text
61dbe7ced4e3bde55ebdedb17074b6fdd32cc0ccfa24bcea5f152920ed0ffc6f  classified.md
8b50e643a01eb0c1a4bc377ac698f32d2862ed94da4c2b3d872f198527ad0426  overlap.md
d7e208cde80eab08870882ddfcbc43e019cac7e3f4f587c3aa2215db98da1b80  centers.md
```

## Editorial response

The integrated version now selects pages before paying bases, fixes the reference to the cross-edge argument, states when the charged edge is present, and identifies which crosses and unit covers are used. The three-owner fan application retains its common-vertex assumption. The separate demand argument covers the other three-owner configurations.
