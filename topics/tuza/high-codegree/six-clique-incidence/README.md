# Every six-clique reduces at degree eleven and book number five

**Theorem.** Let $G$ be a finite simple graph of maximum degree at most eleven, with each edge in at most five triangles. If $G$ contains a six-clique, it admits a nonempty packing–covering edge reduction. Consequently any edge-minimal counterexample to Tuza’s inequality under these bounds is $K_6$-free. In particular the five common neighbors of an edge in five triangles induce a $K_4$-free graph.

The common-neighbor conclusion follows by adjoining the two endpoints to a four-clique in their common neighborhood. The theorem eliminates all exterior configurations of a six-clique, including cases where one exterior vertex supplies triangles on several clique edges. Tuza’s original conjecture asks whether the triangle edge-cover number is always at most twice the edge-disjoint triangle packing number. The degree-eleven case at book number five remains open. **Lean or Rocq verification is ⬜ None.** [Tuza’s original statement](https://doi.org/10.1007/BF01787705) · [Puleo’s edge reductions, Definition 4.2 and Lemma 4.3](https://doi.org/10.1016/j.ejc.2015.03.006) · [Eligibility and prior work](../../eligibility.md)

## What a certificate proves

A certificate consists of a nonempty edge set $F$, an edge-disjoint triangle packing $S$ and an edge set $X$. Every triangle containing an edge of $F$ must meet $X$, every edge of $S$ outside $F$ must belong to $X$, and $|X|\leq2|S|$. A packing in $G-(F\cup X)$ extends by $S$. A triangle edge cover there extends by $X$. The two bounds imply that Tuza’s inequality on this smaller graph implies it on $G$. Edge deletion preserves the two hypotheses of the theorem.

Write $C$ for the six centers. For each exterior vertex $p$ with at least two neighbors in $C$, retain the block $B_p=N(p)\cap C$. Each clique edge has four interior common neighbors and room for at most one exterior common neighbor. Consequently two blocks intersect in at most one center. To enumerate all labelled families, choose any collection of blocks of size at least three whose sets of pairs are disjoint. For each unused pair independently choose whether it is a two-element block. This gives 185,521 families, or 592 under all permutations of the centers. A second enumeration decides the first unused pair recursively and obtains the same partition. [Independent census and explicit certificates](review/README.md)

| Proof covering an incidence family | Isomorphism classes |
|---|---:|
| Clique and exterior incidences suffice | 550 |
| Cover and packing on selected center stars | 41 |
| Previously verified case with fourteen distinct two-element blocks | 1 |
| Total | 592 |

### The first 550 families

Choose a nonempty packing $A$ in $C$ and a set $X_0$ of clique edges. A clique edge is safe if every interior triangle containing it meets $X_0$. Require all edges of $A$ to be safe. In each block $B_p$, choose a matching of safe edges outside $E(A)$. For each matched edge $ij$, pack $ijp$ and select the two spokes $ip,jp$. This costs exactly two selected edges per additional triangle. Select enough further spokes at $p$ to meet every remaining exterior triangle on an edge of $E(A)\setminus X_0$. The initial budget for these extra spokes is $2|A|-|X_0|$.

Distinct blocks use distinct clique edges. Matching within a block prevents reuse of a spoke. Mark the packed edges that were not selected. They are all clique edges. Every triangle on them is covered by safety or by the indicated selection in its unique exterior block. The positive packing and the budget make the marked set nonempty. The verifier reconstructs all matchings and covers from the clique-edge masks and checks the ambient conditions for each family. The 550 certified families account for 180,644 labelled instances. This part uses only the triangle bound on the clique edges. [Certificate data](core-certificates.json) · [Independent ambient reconstruction](review/README.md)

**A hand-checkable sufficient condition.** Without degree or book assumptions, suppose four edges of the clique have no exterior common neighbor and form a linear forest, allowing isolated vertices. Up to relabelling the four edges are $01,12,23,34$ or $01,12,23,45$ or $01,12,34,45$. In each case pack $012,045,135,234$ and mark the four forest edges. Select the other eight packed edges. The three unused clique edges $03,14,25$ form a matching. No one of them joins the ends of a two-edge path in the forest, so their union with the forest is triangle-free. Thus every interior triangle meets a selected edge. Every triangle on a marked edge is interior. Seven exterior-free clique edges always contain a suitable forest, and six need not, as shown by the free-edge graph $K_4$ with two isolated vertices. [Elementary forcing proof and independent finite check](review-forest/README.md)

### The choices at a center

The remaining proof can use edges exterior to the clique. For center $i$, put $D_i=G[N(i)\setminus C]$. It has at most six vertices. A vertex $p$ in a retained block containing $i$ is called a page at $i$ and has weight $w_p=|B_p|-1$. Its other center neighbors are disjoint from those of every other page at $i$. Thus the positive weights sum to at most five. A private neighbor has weight zero. Pad the list to length six with isolated weight-zero positions. The number of triangles on $ip$ is exactly $w_p+d_{D_i}(p)$.

A spoke in zero triangles reduces by marking it and taking an empty packing and cover. For a spoke in a unique triangle, mark that spoke, pack the triangle and select its other two edges. We may therefore assume the number on each actual spoke lies between two and five. The computation admits weight-zero isolated positions as padding. Every unpadded graph is represented. Padding cannot improve a matching or a triangle packing, and an isolated padded vertex can always be omitted from a selected cover.

For the 41 families considered here, 13 different positive weight lists occur. Up to relabelling within equal weights, there are 9,057 admissible local graphs across those lists. The full link of $i$ consists of the five-clique $C\setminus\{i\}$, the exterior graph $D_i$, and disjoint sets of $w_p$ edges from each page to that five-clique. Its isomorphism type follows from the weights and $D_i$. A matching and covering set in this link can reduce the single star. We also allow packing triangles wholly within the link, selecting their three edges. Each of the 5,582 discarded types has a positive single-star certificate. The other 3,475 types go into the calculation below. The [per-signature counts](results.json) allow each of the 13 comparisons to be replayed.

### Combining the six centers

Each of the [41 templates](templates.json) specifies a partition of $C$ into triples, edge-disjoint clique triangles and some page triangles $ijp$ for $ij\subseteq B_p$. The chosen pairs at any one page form a matching. Write $S_0$ for this initial packing. Select the six clique edges within the two triples. They meet every triangle in $C$. For each page triangle whose clique edge crosses the partition, require at least one of its two spokes to be selected. These requirements include page triangles outside the packing. All triangles using a clique edge will therefore be covered. Mark all fifteen clique edges.

At $i$, let $P$ be the page vertices, let $T\subseteq P$ be those whose spoke was spent in $S_0$, and let $Q\subseteq P$ denote the required selected spokes, identified with their exterior endpoints. The following two choices use only further triangles and edges available at this center.

1. **Mark all exterior spokes at $i$.** Choose a triangle packing $A$ in $D_i$ and a matching $M$ avoiding its edges. The matching must avoid endpoints in $T$. Pack $A$ and the triangles obtained by joining edges of $M$ to $i$. Select all edges of $A$ and $M$ and the spokes to a set $V\supseteq Q$ covering the edges of $D_i$ outside $E(A)\cup M$. Every triangle on a marked spoke using two exterior vertices is now hit. The contribution to $|X|-2|S|$ is $|A|+|V|-|M|$. Minimize this integer over the stated choices.
2. **Leave the exterior spokes at $i$ unmarked.** Select all spokes to $T\cup Q$. Use a maximum matching of the induced graph $D_i[Q\setminus T]$, pack its triangles through $i$ and select its matching edges. The packed spokes are free and already selected. Every spent unmarked edge is selected. The cost contribution is $|T\cup Q|-\nu_m(D_i[Q\setminus T])$, where $\nu_m$ is the matching number.

For each possible labelled local graph take the cheaper of the two choices. Then maximize that cost over the retained local graphs and all identifications of equal-weight pages. This order lets the choice of which stars to mark depend on the actual graph. Denote the resulting upper bound at $i$ by $c_i$. No consistency assumption between sites is needed to sum upper bounds.

The edge sets of $D_i$ and $D_j$ are disjoint when $i\ne j$. An edge common to both would have two exterior endpoints both adjacent to the same pair $i,j$, exceeding the clique-edge bound. Sites can share an exterior vertex, which causes no conflict between their matchings or triangle packings. The only spokes already used in $S_0$ are precisely those ruled out by $T$. All triangle packings can therefore be combined, and every spent unmarked edge is selected. Every triangle on a marked edge either uses a clique edge or consists of a marked spoke and an edge of its actual $D_i$. The two preceding coverage checks exhaust these possibilities, whatever edges exist elsewhere in the graph.

For each template the verifier computes

$$
6-2|S_0|+\sum_{i\in C}c_i.
$$

The value is zero for 40 templates and $-1$ for one. Thus $|X|\leq2|S|$ in every case. The marked set contains the fifteen clique edges.

### Joining the last case

The remaining family consists exactly of distinct two-element blocks on fourteen of the fifteen pairs. The six center degrees are at most eleven and each present page spoke lies in at most five triangles. These are the hypotheses of the earlier one-missing-page theorem, whose separate endpoint check covers all 23,808,384 ordered identifications. This finishes the partition of all 592 families. [One-missing-page proof and independent reviews](../one-missing-page/README.md)

## Reproduction

Run from this directory with Python 3.10 or later and a C++20 compiler. The main replay compiles its local cost routine in a temporary directory, reconstructs the partition and certificates, and checks the stored output.

```sh
python3 verify.py
python3 review/check.py --audit-search
python3 review-forest/check.py
```

The main replay uses only the Python standard library and the repository’s [C++ site evaluator](../one-missing-page/site-profiles.cpp). Its default invocation is read-only. [Recorded result](results.json) · [One-missing-page replay](../one-missing-page/README.md#verification)

Two further non-blind, agent-assisted reviews checked the local inputs and the assembly of the 41 templates. The local review reconstructed 5,582 single-center certificates and verified witnesses on all 464,083 retained boundary coordinates. The template review enumerated labelled exterior graphs directly and recomputed the 41 upper bounds. The frozen 41 template rows agree exactly with the main replay. The independent census, the template list and the one-missing-page theorem partition the same domain. [Independent local review](review-sites/README.md) · [Independent template and ambient review](review-templates/README.md)

```sh
python3 review-sites/check.py --rediscover-singletons
python3 review-templates/review.py
```
