# Independent review of the cut with priority for pair positions

25 December 2026. **Pass for the stated partial theorem and the test allowing repetitions.** A separate OpenAI Codex agent performed this nonblind mathematical review. No Lean or Rocq verification. The review makes no priority claim.

## Scope and inputs

I checked the [argument](priority.md) against the [packing setup](README.md), the argument for [independence within one face](checkpoint.md#the-cut-cover) and the definitions of the packing and transversal numbers in the [Tuza eligibility record](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/eligibility.md). The target concerns every finite simple graph. Here one fixes a maximum packing of size $k$, chooses $r$ exceptional owners of type 3 and leaves $m$ other exceptional owners. The residual graph $R$ excludes the edges of all exceptional owners. The count $u$ includes each position opposite an unused spoke even when several such positions have the same spoke.

The bound

$$
\tau(G)\le 2k+m+(19u-r)/96
$$

requires that each packed spoke be opposite at most one position among **all** chosen owners. Repetition at unused spokes is harmless. The earlier estimate in Section 3 and its formulas for $C,A$ allow both kinds of repetition. The condition $m=0$ and $19u\le r$ suffices for Tuza under the packed-spoke hypothesis. No conclusion for all type 3 families or all graphs follows from this review.

I checked the uses of the [unit lemma](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/packing-units/units.md), [tip lemma](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/packing-units/path.md), [local obstruction](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/packing-units/interactions/forest/forest.md#the-local-packing-obstruction) and [both pair exchanges](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/proof.md). The needed parts apply without a forest, tightness or minimality assumption. The local obstruction applied at both owners allows at most one demand per pair. The first exchange excludes equal tips and places both opposite spokes in four-cliques sharing the same opposite edge. That label is unique because a packed edge belongs to a unique unit. By the second exchange two demands on different positions of one owner share an edge. The other owners are distinct and packed edges cannot be connectors, so only the connector can be shared. Comparing every further demand with one on a different position gives the same connector. It meets the owner in exactly one endpoint. The two choices of remaining vertex give exactly two demands at a nonuniform owner.

## Cut and repairs

After paying the other exceptional owners in full, the remaining triangles are in $R$, chosen owners, their pages, pair demands or three-owner demands. A triangle with two edges of one owner is that owner. A same-bit edge always exists on a triangle, which covers the three-owner case. A split owner needs the opposite spoke for its pages. Each specified position is uniquely bought with probability $1/4$ and is bought with probability $1/2$ overall. Thus the cost before charges and repairs is at most $3m+2(k-m-r)+3r/2+u/4$ in expectation.

The priority purchase in a four-clique pays an opposite pair and at most one other edge. Two distinct requests incur the charge that permits the third purchase. For three requests the packed triangle covers the unit and no selection is made. In a five-clique, two requests fit in a triple and pair partition, whether incident or disjoint. With one charged face buy that face and the opposite pair of vertices' edge. One extra payment suffices for the other face. Two charged faces pay for both packed triangles. These rules need no independence across faces. Each selection pays for its label in its own unit budget, so taking the union of purchases saves at least the number of selections minus the number of distinct selected labels.

A missed pair has both owner edges crossing, which forces the connector endpoints to agree. A demand with two nonuniform ends belongs to a larger connector group, so the first repair leaves none uncovered. There are at most $Y/2$ such groups, each paid with probability $1/2$. At a singleton group the other two vertices are distinct and outside the connector. Conditional on agreement of its endpoints, those two bits are still independent and fair, giving the claimed probability $3/8$ unconditionally.

For the second repair, after the connector purchases, a missed demand would need two incident omitted positions at one label. Matching omissions prevent this. At a label with two disjoint preferred edges their expected crossing count is one. With no such pair a nonempty family is a star or a triangle. In a star the events of having some equal-bit edge and of having some crossing edge each have probability $1-2^{-h}$. In a triangle the union bound on the three requests is $3/4$, equal to the probability of some crossing edge. A label without preferred positions has selection probability zero. These are unconditional comparisons. Matching savings concern distinct owner edges, while the duplicate savings concern labels in $R$. Thus the two savings add in expectation even under dependence. Taking the smaller of the two expected cover bounds is valid.

## Request probabilities and constants

A unit contains at most one vertex of a given exceptional owner. For any two marks at one packed face, a common owner vertex outside the unit would force different owner vertices on the face by edge-disjointness. Distinct tips then give a triangle of $R$ through the packed edge between them with an outside vertex, violating the unit lemma. Equal tips give a forbidden pair demand by the first exchange. This last exclusion permits using the independence argument even though the initial theorem in the cut note had a no-pair hypothesis. The reasoning includes two marks using one spoke in either orientation.

Condition on all three face bits. Each request fixes two private bits and the sets of private bits are pairwise disjoint. The conditional joint distribution is therefore a product with parameter $1/4$ independent of the conditioning values. The three sets of marks grouped by edge give independent request indicators with probabilities $x_i$. The charge expression counts exactly two or three requested edges. For selection subtract from the event of some preferred request the event that all three edges are requested, restoring the intersection of this latter event with no preferred request. The restored factors are $q^{b_i}-q^{a_i}$. They remain valid when an edge has no marks. With no preferred positions the expression cancels to zero, including on each face of a five-clique.

Under the distinctness hypothesis the charge probabilities for zero through three marks are $0,0,1/16,5/32$. There are $3r-u$ marks and exactly $H$ preferred marks. Losing at most $1/64$ to the event that all three edges are requested gives selection lower bounds $15/64,27/64,36/64$ for one through three preferred marks. Hence $C\le5(3r-u)/96$ and $A\ge3H/16$. Weighting the repairs by $1/9,8/9$ bounds the additional payment by $H/3+Y/4+Z/3\le r/3$. This gives the stated coefficients of $u,r$, including the empty family.

## Finite checks

With Python 3.10 or later and assertions enabled, run the [independent audit](priority-audit.py) from this directory.

```sh
python3 -B priority-audit.py
```

I ran Python 3.13.5. All checks passed. The script tests each purchase choice for canonical unit packings up to vertex renaming, including ties for priority. It enumerates the requesting subsets for each ordered array of preferred and other counts through eight total marks. It also compares the expected crossing matching size against the smaller of the equality and union bounds on every graph of preferred edges on six vertices.

For the last tests it reconstructs actual packings, checks maximal cardinality by branching on triangle inclusion, identifies the units and tips and checks both covers on every cut of the owner vertices modulo complementation. The repeated example comes from [the two-by-two example](pair-obstruction.py). The singleton is a relabeling of the [repeated-connector example](https://github.com/ProgramComputer/open-math-research/blob/64f5f7f99b152c7ff93c4c0a54852a640e7dfd79/topics/tuza/connections/frontiers/transport/verify.py). The last graph glues two copies along the connector. These examples exercise the two repairs and their cost calculations. They do not exhaust possible intersections in general graphs. The proof above handles arbitrary sizes.

```text
4 vertices, legal choices tested 32
5 vertices, legal choices tested 96
ordered arrays through eight marks 3003
labeled graphs of preferred edges on six vertices 32768
repeated packing 6 cuts modulo complementation 128
singleton packing 7 cuts modulo complementation 32
shared packing 14 cuts modulo complementation 512
```
