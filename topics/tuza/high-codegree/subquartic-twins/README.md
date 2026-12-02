# True twins with a ten-vertex subquartic common graph

**Reviewed local reduction, 2026-12-02.** If adjacent true twins have ten common
neighbors and their induced common graph has maximum degree at most four,
the pair is reducible in Puleo’s sense. This applies to the stated
codegree-ten configuration at maximum degree eleven.

**Formal verification: ⬜ None.** There is no checked Lean or Rocq proof.
The [proof below](#analytical-criterion), [producer replay](verify.py),
[recorded verification](verification.json), and [independent review](review/README.md)
are separate materials. No full Tuza resolution or priority claim is made.

## Analytical criterion

Suppose adjacent vertices $u,v$ have exactly the same other neighbors $C$.
Put $H=G[C]$. No bound on other vertices' degrees is needed for the following
criterion. If a nonempty set $Z\subseteq C$ and edge-disjoint matchings
$M_u,M_v$ in $H-Z$ satisfy

$$
|E(H-Z)|+2|Z|-1\leq 2(|M_u|+|M_v|),
$$

then $\{u,v\}$ is reducible in Puleo's sense.

Indeed, choose $z\in Z$, pack $uvz$ and all endpoint triangles based on the
two matchings, and select

$$
X=E(H-Z)\cup\{uv\}\cup\{ux,vx:x\in Z\}.
$$

The packed triangles are edge-disjoint. Every triangle through either endpoint
is covered by $uv$, a selected spoke to $Z$, or an edge of $H-Z$. All packed
edges outside the endpoints are in $X$, and the displayed inequality is exactly
$|X|\leq2|S|$. Edges from common vertices to exterior vertices do not create
new triangles through $u$ or $v$, because the endpoint neighborhoods are exact.

Thus, if $q_2(J)$ denotes the largest edge count in a union of two
edge-disjoint matchings of $J$, a useful condition is

$$
|E(H-Z)|+2|Z|-1\leq 2q_2(H-Z).
$$

The residual graph need not have maximum degree two. For example, for
$H=K_{3,3}\cup4K_1$, deleting one vertex from each bipartite part leaves a
four-cycle, and the criterion passes. This particular example also has easier
singleton reductions; it only illustrates the distinction between hypotheses.

## Exact finite consequence

If $|C|=10$ and $\Delta(H)\leq4$, the pair is reducible. All $108,376$
unlabeled ten-vertex subquartic graphs have explicit certificates:

| Common graphs | Certificate |
| ---: | --- |
| 1 | Empty $H$: pack $uvc$ and select $uv$. |
| 108,308 | The criterion with $|Z|=1$. |
| 67 | The criterion with $|Z|=2$. |

Of these graphs, $2,564$ satisfy the hypothesis of Kandasamy's existing
Lemma 4.6; $105,812$ do not. The finite lemma therefore verifies a larger
local configuration class than that lemma, without asserting priority over
other possible reductions.

The $67$ two-deletion cases have an exact structural description: their
nonisolated part is four-regular of even order. There is one such graph on six
nonisolated vertices, six on eight, and sixty on ten. Every other nonempty
input admits the one-deletion criterion. The converse assertion and the
two-deletion witnesses are checked by enumeration.

The parity obstruction to a one-deletion witness in those $67$ cases is
elementary. If the nonisolated part has even order $t$ and is four-regular,
deleting an active vertex leaves $2t-4$ edges but the two matchings together
use at most $t-2$ edges, since each is on $t-1$ active vertices. The criterion
would require at least $t-1$ edges. Deleting an isolate instead leaves $2t$
edges and cannot satisfy it either. Thus two deleted vertices are necessary
for this specific criterion in those cases.

For any ten-vertex graph, a successful set in this criterion has size at most
three. Writing $r=|E(H-Z)|$ and $k=|Z|$, the criterion and
$q_2(H-Z)\leq\min(r,2\lfloor(10-k)/2\rfloor)$ force
$2k-1\leq r\leq4\lfloor(10-k)/2\rfloor-2k+1$, which is impossible for
$k\geq4$. The producer tests sizes one through three; none of the subquartic
inputs needs size three.

This covers a sparse range of the codegree-ten case at maximum degree eleven:
such an edge has twin endpoints of degree eleven. Common graphs of maximum
degree at least five remain outside the finite consequence. In particular,
$H=K_{10}$ gives the existing complete-graph pair obstruction; no universal
two-center claim is being inferred. Dense-block reductions with larger marked
sets are a separate approach.

## Reproduction and checking

From the repository root, with Python 3, a C++20 compiler named `c++`, and an
existing nauty `geng` executable:

```sh
python3 topics/tuza/high-codegree/subquartic-twins/verify.py \
  --geng /absolute/path/to/geng
python3 topics/tuza/high-codegree/subquartic-twins/review/check.py \
  --geng /absolute/path/to/geng
```

Both commands are read-only in the repository by default: binaries, graph6
inputs and witness tables are generated in temporary directories. Add
`--work-dir /path/to/replay` to retain intermediate files, or `--output
/path/to/report.json` to save a report explicitly. The producer also accepts
`--cxx` for a different compiler command. The large witness tables are generated
during replay and are not included in this package.

The original replay generates all inputs with `geng -q -D4 10`, searches the
matching criterion and checks every expanded packing and cover. Its compact
record is [verification.json](verification.json), including source, input and
witness SHA-256 hashes and all 67 exceptional graph6 codes. The independent
cut/flow reconstruction is documented in [review/README.md](review/README.md),
with its own [checker](review/check.py), [constructor](review/reconstruct.cpp)
and [recorded result](review/results.json). It does not use the producer or
its witness table. The [file manifest](sha256.json) records the packaged proof,
programs and reports.

The recorded generator was built from nauty revision
`30199e042566a365834ae8979cd71ea1d74f0e2d` in
[lonnen/nauty](https://github.com/lonnen/nauty/tree/30199e042566a365834ae8979cd71ea1d74f0e2d),
using `./configure --enable-tls` and `make geng`. Its binary SHA-256 is recorded
in both replay results. A different correct generator build may choose
different labelled representatives; all fresh witnesses are checked directly.

[scan.cpp](scan.cpp) enumerates all choices of $Z$ of sizes one, two and three.
For each $Z$, it searches the first matching and computes the largest second
matching after excluding the first matching's edges. Matching search is only
an optimization step; no optimizer is trusted by the witness check.

[check_witnesses.py](check_witnesses.py) imports no producer routine or matching
solver. Each witness row is `graph6 Z_mask M_u_mask M_v_mask`; common-vertex
masks use labels $0,\ldots,9$, and matching edge masks use graph6 pair order
$(0,1),(0,2),(1,2),\ldots$. It reconstructs $S,X$, checks every endpoint
triangle, checks packing disjointness and spent edges outside the endpoints,
and checks the integer budget. Local graph labels are centers $0,1$ and common
vertices $2,\ldots,11$.

The producer and independent replays both check all $108,376$ graphs.
Completeness uses nauty’s graph generation; each replay regenerates its input.
The independent review does not reimplement or formally verify nauty.

## Sources, overlap and search limits

The reduction definition is [Puleo, Definition 2.1 and Lemma 2.2,
European Journal of Combinatorics 49 (2015)](https://doi.org/10.1016/j.ejc.2015.03.006).
[Kandasamy, arXiv:2610.15269v1, Lemma 4.6](https://arxiv.org/html/2610.15269v1#S4.SS1)
was directly inspected. It assumes that deleting a single common vertex leaves
maximum degree at most two. Its proof is the corresponding special case of
the construction above; that mechanism is credited to Kandasamy. The present
investigation relaxes the residual-degree condition and verifies the whole
ten-vertex subquartic common-graph domain.

Bounded searches on 2026-12-02 used `Tuza reducible adjacent twins bipartite
common neighborhood`, `Tuza conjecture twin vertices complete tripartite
reducible pair`, `"Tuza" "two matchings" twins`, `"Tuza" "common
neighborhood" "matchings"`, `"Tuza" "subquartic" "common"`, and related
cone/suspension formulations. GitHub and X were included through domain
queries `site:github.com "Tuza" "twins"`, `site:github.com "Tuza" "two
matchings"`, and `site:x.com "Tuza" "twin"`. No exact broader local statement
was located. Many generic searches returned unrelated results; indexed X and
GitHub search is incomplete, and no exhaustive code/archive audit was done.
These searches do not establish novelty. Primary local statements above were
checked; no external proof was formalized.
