# Dense twelve-vertex twin blocks

**Reviewed local reduction, 2026-12-02.** An induced twelve-vertex block with
at most five missing edges is reducible under maximum degree eleven, with
the stronger boundary condition stated below. The
[independent agent-assisted review](review/README.md) passed.

**Formal verification: ⬜ None.** No Lean or Rocq theorem covers this result.
The [proof below](#whole-block-theorem), [original replay](verify.py),
[saved certificates](certificates.json), [verification record](verification.json)
and [independent replay](review/review.py) are supplied. No full Tuza result
or priority claim is made.

## Whole-block theorem

Let $U$ induce $K_{12}-F$ in a finite simple graph $G$, with $r=|E(F)|\leq5$. If at most $r+6$ edges join $U$ to its complement, then $U$ is reducible in Puleo's sense. In particular this holds whenever $\Delta(G)\leq11$.

This statement does not require a triangle-codegree assumption. In the user's codegree-ten configuration, the endpoints are adjacent twins of degree eleven and the ten common vertices carry $F$, so the theorem applies directly when at most five common edges are missing.

The proof is uniform: construct at least eighteen edge-disjoint triangles inside the block; find a balanced partition whose two parts contain every missing edge internally; select all present within-part edges and every edge leaving the block. The cost is

$$
(30-r)+|E(U,V(G)\setminus U)|\leq36\leq2|S|.
$$

Every triangle wholly in $U$ meets the within-part selection, and every triangle meeting $U$ with an exterior vertex uses a selected boundary edge. All packed triangles lie inside $U$, so the spent-edge condition is automatic. This proves the degree-independent boundary version.

When $\Delta(G)\leq11$, a block vertex of missing degree $d_F(x)$ has internal degree $11-d_F(x)$ and at most $d_F(x)$ exterior neighbors. Therefore the boundary has at most $2r$ edges. The cost is at most $30+r\leq35$, strictly below the thirty-six credits supplied by eighteen triangles.

## Eighteen triangles after any five deletions

First construct a twenty-triangle decomposition of $K_{12}$ minus a perfect matching. On $\mathbb Z_{13}$, develop the two triples

$$
\{0,1,4\},\qquad\{0,2,7\}
$$

by all thirteen translations. Their nonzero differences cover every residue once up to sign, so the resulting twenty-six triples cover each edge of $K_{13}$ exactly once. Delete vertex $12$. The twenty remaining triples decompose $K_{12}$ minus a perfect matching. The [checker](verify.py) independently verifies every pair and the perfect-matching leave.

Two elementary relabellings of this fixed design suffice:

1. Its leave can be sent to any prescribed perfect matching.
2. Given such a leave $M$ and a triangle $T$ avoiding $M$, the decomposition can also be chosen to contain $T$. A triangle avoiding $M$ meets three different matching pairs. Map the three matching pairs used by any fixed base triangle to those three pairs, choose their endpoints to map the triangle, and map the remaining matching pairs arbitrarily.

It is enough to prove the claim when $F$ has exactly five edges; fewer missing edges can be extended arbitrarily to five. Consider the following exhaustive cases.

**A missing triangle occurs.** Choose such a triangle $T$ and any missing edge $e$ not among its three edges. Complete $e$ to a perfect matching $M$ avoiding the edges of $T$. This is possible on twelve vertices, since at most three unmatched vertices of $T$ need partners outside $T$. Choose a decomposition with leave $M$ and containing $T$. Three missing edges lie in $T$, one lies in the leave, and at most one remains. Discard $T$ and at most one other packing triangle. At least eighteen remain.

**The missing graph is triangle-free and has a matching of size at least three.** Put three missing matching edges into the leave. At most two missing edges remain outside the leave, so deleting at most two packing triangles suffices.

**It is triangle-free with matching number two.** Choose a missing matching of size two. The three remaining missing edges are not pairwise disjoint, or they would themselves be a size-three matching. Choose two that form a path $a-b-c$. Its closing edge $ac$ is not missing, by triangle-freeness, and the other two edges were not chosen for the leave. Thus the triangle $abc$ avoids the chosen two leave edges. Complete those edges to a perfect matching avoiding the triangle, and prescribe that triangle in the decomposition. It contains two missing edges; only one other missing edge lies outside both it and the leave. Again at most two packing triangles are discarded.

**It is triangle-free with matching number one.** A pairwise intersecting family of edges without a triangle is a star. Thus $F$ is a five-edge star. Choose two base packing triangles through one vertex; they meet only at that vertex. Map that vertex to the missing star center, their four other vertices to four missing leaves, and the center's leave partner to the fifth leaf. All missing edges lie in the leave or those two triangles. Delete the two triangles.

This proves $\nu(K_{12}-F)\geq18$ for every $F$ with at most five edges. It is a lower bound, not a claim that eighteen is always the exact packing number.

## A balanced cut respecting all missing edges

Any graph with at most five edges on twelve vertices has at least two isolates and no component of order greater than six. Its components can be partitioned into two sets of six vertices:

- a component of order six supplies a part directly;
- a component of order five can be joined to one isolate;
- a component of order four can be joined to two isolates;
- if the largest component has order three, use two such components when available; otherwise there are at least three isolates and one three-vertex component can be completed;
- if all nontrivial components have order two, use three of them, or fill with isolates when fewer than three occur.

No missing edge crosses this partition. The selected within-part edges of $K_{12}-F$ therefore number $2\binom62-r=30-r$ and meet every internal triangle. This completes the whole-block proof.

## Comparison with Kandasamy's dense block

[Kandasamy, arXiv:2610.15269v1, Lemma 4.8](https://arxiv.org/html/2610.15269v1#S4.Thmtheorem8) treats the degree-ten case $K_{11}$ minus at most five common edges. That argument starts with a seventeen-triangle packing whose leave is a four-cycle, prescribes missing edges in the leave or a deleted triangle, and uses a $5+6$ partition with all missing edges internal. Its local cover is $25-r$, and the exterior-degree charge is at most $2r$.

The present analogue uses the different even-order design: twenty triangles and a perfect-matching leave on twelve vertices. The matching/triangle/star case split shows only two triangles need be lost, and the $6+6$ cut costs $30-r$. The exterior-degree accounting and the idea of placing missing edges in a leave or prescribed packed triangles are inherited from that approach; novelty has not been checked.

## A sharp warning at six missing edges

Take $F=P_7$ on seven common vertices, so $r=6$. The block $J=K_{12}-P_7$ has sixty edges and ten odd-degree vertices. Every triangle packing leaves an odd degree at those ten vertices, hence at least five edges uncovered. Thus

$$
\nu(J)\leq\left\lfloor\frac{60-5}{3}\right\rfloor=18.
$$

Every triangle cover has size at least twenty-five. Indeed deleting only twenty-four edges would leave a triangle-free graph with thirty-six edges, which by Mantel's equality case would be $K_{6,6}$. That would force all edges of the connected seven-vertex missing path inside the two parts, impossible because neither part has seven vertices. Conversely the five missing-graph isolates and the seven path vertices give a complete $K_{5,7}$ subgraph with thirty-five edges, so a triangle cover of size twenty-five exists.

Paying for all twelve exterior edges permitted by the degree bound would therefore cost at least $25+12=37$, while any internal packing supplies at most thirty-six credits. The checker also enumerates every cut and obtains minimum cut-cover cost twenty-five.

This is a barrier to extending **this charging method** verbatim, not a counterexample to whole-block reducibility or to Tuza's conjecture. Exterior edges may be covered more cheaply or lie in no triangle, and minimal-counterexample conditions may further restrict their arrangement. A new step at six deletions must exploit that exterior structure rather than demand nineteen internal triangles, which are impossible for this path.

## Exact checks and reproducibility

From the repository root, with Python 3 and an existing nauty `geng`:

```sh
python3 topics/tuza/high-codegree/dense-block/verify.py \
  --geng /absolute/path/to/geng
python3 topics/tuza/high-codegree/dense-block/review/review.py
```

Both commands are read-only by default. Add `--output /path/to/report.json`
to save a replay report explicitly. The producer additionally accepts
`--write-certificates /path/to/certificates.json` to retain a freshly generated
witness set. No pre-existing development file or workspace path is needed.
The independent replay needs only Python standard-library modules and the
bundled certificates; it imports neither the producer nor nauty.

The original replay constructs the cyclic base design, applies the case
construction, checks every packed triangle and edge-disjointness condition,
finds the balanced cut, checks every internal triangle cover, and verifies
the worst-case boundary budget. It tests all missing-graph isomorphism
classes on ten vertices with zero through five edges: $1,1,2,5,11,26$,
totaling forty-six. Five edges have at most ten nonisolated vertices, so
this domain represents every missing graph on twelve vertices.
[certificates.json](certificates.json) contains the full positive packings,
cuts and internal covers. Every checked degree-eleven instance has at least
one unit of budget slack.

The [independent audit](review/README.md) checks the uniform paper argument
and freshly generates the same forty-six isomorphism classes by connected
component multisets with exhaustive degree-partition canonicalization. It
checks the supplied witnesses and both boundary bounds without nauty. Its
[results](review/results.json) also include a separately constructed
eighteen-triangle packing in $K_{12}-P_7$, establishing that the packing
upper bound used in the method obstruction is attained. The exact path
parameters are therefore $\nu=18$ and $\tau=25$.

The paper theorem does not depend on nauty completeness. The
[verification record](verification.json), independent [result](review/results.json)
and [file manifest](sha256.json) record exact source/data hashes. The recorded
generator was built from nauty revision
`30199e042566a365834ae8979cd71ea1d74f0e2d` in
[lonnen/nauty](https://github.com/lonnen/nauty/tree/30199e042566a365834ae8979cd71ea1d74f0e2d),
using `./configure --enable-tls` and `make geng`. Its binary hash is in the
original verification record. The review is agent-assisted and non-blind;
no human peer review or proof-assistant kernel verification is claimed.
