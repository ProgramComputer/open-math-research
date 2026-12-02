# Independent review of subquartic ten-common true twins

**Verdict: accepted, 2 December 2026.** This is an agent-assisted, non-blind
mathematical and exact computational peer check. All 108,376 relevant common
graphs have independently reconstructed positive certificates. **Lean/Rocq
verification: none.** No priority claim or full Tuza resolution is made.

## Exact statement checked

Let $G$ be any finite simple graph with adjacent vertices $u,v$ satisfying

$$
N(u)=C\cup\{v\},\qquad N(v)=C\cup\{u\},\qquad |C|=10.
$$

If $H=G[C]$ has maximum degree at most four, then $\{u,v\}$ is reducible in
the packing–covering sense below. There is no restriction on edges from $C$
to the rest of $G$, nor on degrees away from $u,v$. Thus the result applies
to a codegree-ten edge in a graph of maximum degree eleven when its common
graph is subquartic. It does not cover all codegree-ten common graphs.

This is a supporting result toward [Tuza's inequality](https://doi.org/10.1007/BF01787705),
$\tau(G)\leq2\nu(G)$, where $\tau$ is minimum triangle edge transversal
size and $\nu$ is maximum edge-disjoint triangle packing size. The original
source and eligibility checks are maintained by the parent investigation;
this review performs no new literature or priority search and no remote action.

## Reduction and ambient safety

For a nonempty $Z\subseteq C$, put $J=H-Z$ and $r=|E(J)|$. Suppose $J$
has two edge-disjoint matchings $M_u,M_v$ with total size $m$ satisfying

$$
2m\geq r+2|Z|-1.
$$

Choose $z\in Z$ and set

$$
S=\{uvz\}\cup\{uab:ab\in M_u\}\cup\{vab:ab\in M_v\},
$$

$$
X=\{uv\}\cup\{uw,vw:w\in Z\}\cup E(J).
$$

These are actual edges and triangles. Each matching prevents repeated spokes
at its center; edge-disjointness between the matchings prevents repeated
common edges; neither uses $Z$, so neither meets an edge of $uvz$.
Consequently $S$ is an edge-disjoint triangle packing. The inequality gives
$|X|=1+2|Z|+r\leq2(m+1)=2|S|$.

A triangle containing both centers meets $uv\in X$. A triangle containing
exactly one center has its other two vertices in $C$. If either is in $Z$,
one selected spoke meets it; otherwise its common edge belongs to $E(J)$.
Thus every triangle meeting $\{u,v\}$ is covered. Every packed edge with
both endpoints outside $\{u,v\}$ belongs to $E(J)\subseteq X$.

For completeness, write $G'=G-X-\{u,v\}$. Any triangle packing in $G'$
extends by $S$, because all edges of $S$ outside the centers were deleted
by $X$. Any triangle transversal in $G'$ extends by $X$, because every
triangle through a center is covered and every other triangle either meets
$X$ or survives in $G'$. Therefore

$$
\nu(G)\geq\nu(G')+|S|,\qquad
\tau(G)\leq\tau(G')+|X|.
$$

Tuza's inequality for $G'$ consequently implies it for $G$. Arbitrary
outside vertices and outside triangles do not alter this argument. This
is the standard [Puleo reduction framework](https://doi.org/10.1016/j.ejc.2015.03.006),
also used in [Kandasamy, §2](https://arxiv.org/html/2610.15269v1#S2).

If $H$ is empty, use $S=\{uvw\}$ for any $w\in C$ and $X=\{uv\}$.

## Comparison with Kandasamy's Lemma 4.6

[Amrit Kandasamy, arXiv:2610.15269v1, Lemma 4.6](https://arxiv.org/html/2610.15269v1#S4.Thmtheorem6)
has the same no-private-neighbor true-twin hypotheses, permits $|C|\geq3$,
and assumes that $\Delta(H-z)\leq2$ for some $z$. When $H-z$ is nonempty,
its proof deletes one edge from each odd cycle and colors the remaining
paths and even cycles with two matching colors. Its cover and packing
are precisely the $|Z|=1$ construction above. It handles an empty residual
graph separately. This review checked that exact statement and construction
in the previously retrieved primary paper; it does not independently audit
the paper's full maximum-degree-ten theorem.

The current finite extension replaces the maximum-degree-two condition by
the displayed favorable-matching inequality and allows two vertices in
$Z$. The new computation applies at exactly ten common vertices with
$\Delta(H)\leq4$. It does not strengthen Lemma 4.6 for every common-set size.
Among the generated common graphs, 2,564 satisfy Lemma 4.6's sufficient
hypothesis and 105,812 do not. These counts compare hypotheses; they make no
claim that earlier work lacks other reductions for those graphs.

## Independent reconstruction and completeness

The review read the producer's construction in the parent package, but
neither its search program, witness table, nor summary is an input to this
replay. A fresh `geng -q -D4 10` enumerates all simple graphs of order ten
and maximum degree at most four up to isomorphism, including disconnected
graphs and isolated vertices. All reduction properties are invariant under
relabeling. The resulting universe has 108,376 distinct graph6 records.
Completeness relies on the standard `geng` exhaustive isomorphism generator;
its implementation is not independently proved or formally verified here.

The producer searches pairs of matchings. The independent constructor in
[`reconstruct.cpp`](reconstruct.cpp) instead enumerates bipartitions of
$V(H-Z)$. For each cut it sends integral flow through a network having
capacity two at each vertex and capacity one on each crossing graph edge.
Selected edges therefore form a bipartite graph of maximum degree two,
which is a union of paths and even cycles. Alternating colors on each
component recover two edge-disjoint matchings. Every union of two
edge-disjoint matchings has such a bipartition, although only positive
certificates, not failure claims, are needed here.

The constructor searches all one-vertex choices first, then two-vertex
choices. It finds a certificate for every nonempty graph. The separately
written Python checker in [`check.py`](check.py) decodes the graph6 records,
reconstructs all actual triangles and selected edges, and directly checks
triangle existence, edge-disjointness, budget, coverage of every triangle
at a center, and inclusion of every packed common edge in $X$. It uses
centers labelled ten and eleven, independently of the producer's shifted
common-vertex convention. No optimizer result is accepted without these
checks.

| Case | Independently checked common graphs |
|---|---:|
| Empty common graph | 1 |
| A one-vertex $Z$ works | 108,308 |
| Two vertices are needed by this search criterion | 67 |
| Total | 108,376 |

The last 67 rows mean that the exhaustive cut/flow search found no
one-vertex certificate of this specific form. They do not assert
irreducibility or necessity of two removed common vertices for arbitrary
reductions. In all cases the direct checker confirms nonnegative budget
slack; 54,899 reconstructed witnesses have slack zero and 53,477 have
slack one.

## Reproduction

From the repository root, with Python 3, a C++17 compiler named `c++`, and
an existing `geng` executable:

```sh
python3 topics/tuza/high-codegree/subquartic-twins/review/check.py \
  --geng /absolute/path/to/geng
```

The replay compiles into a temporary directory, regenerates the graph
universe, reconstructs every certificate, and prints its report. It is read-only
in the repository by default. Add `--output /path/to/results.json` to save a
report, or `--work-dir /path/to/replay` for retained intermediate graph6 and
certificate files. The [recorded result](results.json) belongs to the packaged
source hashes. Counts and hashes, including both review source files and
the generator binary, are recorded in the result. This run used the
existing local nauty generator with `NAUTYVERSIONID (26040+HAVE_TLS)`;
its SHA-256 is
`e7e456bdc721d54f68d1e47a920fe3c791481e6d3d7be7fd7590cb10a331c642`.

This review establishes the stated local lemma by a paper reduction plus
an exact finite positive-certificate check. It is independent computational
reconstruction, not a blind review, human review, Lean proof, Rocq proof,
or independent proof-assistant kernel replay.
