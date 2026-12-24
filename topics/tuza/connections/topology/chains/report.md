# Blind review of the five-deletion argument

Agent-assisted review, 24 December 2026. The reviewer received the proposed argument and its checker without authorship or earlier verdicts.

**Verdict.** The stated colored graph theorem and its marked-triangle corollary pass mathematical review. I found no gap. They give a sufficient condition for Tuza's inequality. The general conjecture remains open in this argument. No Lean or Rocq proof was supplied or claimed. The two computations below use exact binary arithmetic.

## Claim and sources

[Tuza, *A conjecture on triangles of graphs*, 1990, abstract](https://link.springer.com/article/10.1007/BF01787705) asks for at most $2k$ edges meeting every triangle whenever at most $k$ edge-disjoint triangles can be packed. Taking $k=\nu_\triangle(G)$ gives the equivalent inequality $\tau_\triangle(G)\le 2\nu_\triangle(G)$. I checked the publisher's abstract. The article body required subscription access.

The proposed theorem assumes a finite simple properly edge-colored graph $F$ with color set $C$. Every component must be ordinary or a copy of $Z$, the circulant on $\mathbb Z/13$ with steps $\pm1,\pm5$. Across **all** copies combined, any color occurs at most three times. Its occurrences in ordinary components are unrestricted. If $c$ denotes vertex cover number and $\rho$ maximum rainbow matching size, the conclusion is

$$
\min_{X\subseteq C} \bigl(|X|+c(F-X)\bigr)\le 2\rho.
$$

The reduction agrees with [Vamshi Jandhyala, *Tuza's conjecture for graphs with an independent set meeting every triangle*, v1, §4.1, equation (3), p. 8](https://hexagonmath.org/pdf/2612.03499v1#page=8). Each triangle must have exactly one marked edge. Two unmarked edges determine at most one triangle, and a marked edge together with an unmarked one also determines at most one. These facts give simplicity and proper coloring. Disjoint endpoints in $F$ prevent repeated unmarked edges, while distinct colors prevent repeated marked edges. Once the marked members $X$ of a cover are fixed, covering the remaining triangles is exactly vertex cover in $F-X$. Unused marks may be omitted. There is no proof here that every graph admits a qualifying marking.

[Jandhyala's Theorem 4.4](https://hexagonmath.org/pdf/2612.03499v1#page=10) gives the ordinary case. [Theorem 4.8](https://hexagonmath.org/pdf/2612.03499v1#page=12) treats exceptional layer components in the independent-set model, with an additive term $t-p$ determined by their projections. The proposed proof uses a multiplicity bound on the exceptional copies of $Z$. It needs neither that model nor $t=p$. It does not address arbitrary exceptional components. This comparison concerns scope only.

## Chain argument and compatibility

Jandhyala's condition $P_b$ is vanishing through reduced degree $b-2$. In the proposed grading a matching of size $i$ has degree $i$, so the same condition is vanishing in all degrees $i\lt b$. The empty matching is in degree zero. The subgraph definition of ordinary agrees with [Lemma 4.2, p. 9](https://hexagonmath.org/pdf/2612.03499v1#page=9), including connectedness, minimum degree at least three, odd cover number and criticality of every edge. It is hereditary. [Proposition 4.7, pp. 11–12](https://hexagonmath.org/pdf/2612.03499v1#page=11) applies because $Z$ is triangle-free. Any obstruction in it needs all thirteen vertices, each of degree four. This forces all its edges.

The colorful argument adapts [Lemma 4.3, p. 10](https://hexagonmath.org/pdf/2612.03499v1#page=10). The distinction is that the subspaces may contain sums of faces without containing the individual faces. I checked the following points.

1. Fix one cocycle $a$ on each original copy of $Z$. For $K\subseteq L$ in that copy, $A_4(K)=M_4(K)\cap A_4(L)$ inside $M_4(L)$. Thus all maps are actual inclusions. Boundaries from degree five land in the kernel. Taking tensor products preserves these inclusions over the field. Deleting colors may split a component, but the factors remain indexed by the original components.
2. The tensor products embed in the ambient chains by union of disjoint matchings, with independent dummy slots. This identification commutes with boundary. The empty matching gives the unit. The splitting into homology and contractible pairs over the field proves additivity of lower bounds, with no further degree shift.
3. For $r=\min_S (|C|-|S|+b(S))$, evaluating at the empty palette gives $d=|C|-r\ge0$. Each nonempty restricted dummy slot kills degree-zero homology. Thus the enlarged bound is at least $|S|$ for nonempty $S$. The facet sum lies in the larger subcomplex by inclusion and is a cycle. For a singleton the sum is the empty face, which also bounds. Only existence of a filling in each subcomplex is required. The choices need no further compatibility.
4. Projection is defined on the ambient face basis, then restricted linearly. A single color occurring twice gives two equal surviving images in the boundary. More repetition gives none. The projected filling on nonempty $S$ has the fixed nonzero boundary of $S$, and its support admits only one basis element of degree $|S|$. Hence some ambient face uses all colors. Removing the dummy vertices leaves at least $r$ real edges. The empty palette gives $r=0$ directly.

## Homology and accounting

For the full component the old bound four follows by deleting one edge. The graph after deletion has cover number at least eight. Deleting its two endpoints from $Z$ leaves cover number at least seven. Both graphs are ordinary. In the quotient by chains avoiding the edge, the face obtained by removing that edge vanishes. The remaining differential is the shifted differential on the endpoint-deleted graph. The long exact sequence gives the claimed bound.

In finite-dimensional chains over a field, a functional vanishing on all cycles factors through the boundary and extends from its image to the preceding chain space. Such a functional is a coboundary. Hence a nonzero restricted class pairs to one with some cycle $z$. Replacing $w$ by $w+a(w)z$ preserves its boundary and lands in the kernel. The degree-three boundary image is therefore unchanged wherever persistence holds. Lower homology never changes. In the full graph, one-dimensional degree-four homology makes the kernel on cycles precisely the old boundaries, so the new bound is five.

The cover number of $Z$ is nine and any single deletion gives eight. Further deletions cannot increase it. The proposed bounds give $c(K)\le 2b_K$ for zero through five deletions. Beyond that range the truncation to three can leave a deficit of at most two, covered by $j/3$ for $j\ge6$. Summing uses $\sum j\le 3|X|$ only over the exceptional copies. Ordinary components need no allowance. At the minimizing retained palette $S=C\setminus X$ the cover cost is at most $2(|X|+b(S))=2r\le2\rho$.

## Independent computation

Use Python 3.10 or later with assertions enabled. No external packages are needed. I ran both commands with Python 3.13.5 from the directory containing the supplied and independent programs.

~~~sh
python3 -B verify.py
python3 -B check_cycles.py
~~~

The supplied checker passed. Restricting the rows of the size-four boundary to surviving columns gives the smaller coboundary space because every absent triple has a zero row. The dual class is the unique nonzero element over $\mathbb F_2$, so graph automorphisms preserve it in cohomology. The 1,298 disjoint orbits account for all 65,780 five-edge deletions.

[The independent checker](check_cycles.py) branches on the least available vertex to enumerate matchings. It obtains boundary ranks $1,25,222,844,1261,351$ from sizes one through six. Homology dimensions in sizes zero through six are $0,0,0,0,1,52,0$.

For persistence the checker uses cycles directly. Four vertex-disjoint two-edge paths supply sixteen matchings, choosing one edge per path. Every boundary term occurs twice. Among 2,691 path families, 2,067 give cycles outside the full size-five boundary image. For each of the 65,780 deletions the checker finds one such support disjoint from the deleted edges, without using orbits. The cycle belongs to the restricted complex and maps to the nonzero full class. Consequently the nonzero dual class restricts nontrivially. Extend a smaller deletion to five edges to obtain the same conclusion.

The checker also examined all 6,527 nonempty subgraphs of minimum degree at least three. For each vertex set, only a matching between vertices of induced degree four can be removed while preserving minimum degree three. Only $Z$ had odd cover number and was edge-critical. The six specified deletions isolate the edge $(2,10)$ and leave cover number eight. The cone kills persistence and places no upper limit on the validity of the inequality itself.

## Readability

The proof is readable. I recommend crediting Jandhyala's Lemma 4.3 at the start of the colorful argument, explicitly identifying shifted degree four with reduced degree three, and saying that projection is defined on the ambient chains. Write all six deleted edges as parenthesized endpoint pairs to avoid ambiguity. These changes clarify provenance and notation. No mathematical repair is required.

## Reviewed snapshots

The SHA-256 digests identify the files before editorial revisions.

| File | SHA-256 |
| --- | --- |
| `README.md` | `850d26de0742ed949d6c0e32556e0b79cdc4fab2425586870af7c7fa55a6eea5` |
| `verify.py` | `ece04c213c47b534076b72651e30ae7744f7a16c08f532f532cfef5bcd2c4961` |
| `check_cycles.py` | `ca478c43135430a155978a2686de80343aed3dc48b13f5b433cbdb44f6349e3a` |
