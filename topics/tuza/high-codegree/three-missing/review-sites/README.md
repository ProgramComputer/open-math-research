# Independent three-missing-edge site domains and singleton review

**Verdict: accepted, 2 December 2026.** A contact-first enumeration
independently verifies all 59,000 local types for the three missing-edge
shapes. All 54 frozen required exclusions have literal checked singleton
certificates: 53 ordinary and one augmented. **Lean/Rocq verification:
⬜ None.** This is an agent-assisted, non-blind review of the geometry,
domains, and specified positive exclusions. Weighted-mixture arithmetic
and global transfer have separate reviews.

## Exact local setting and caps

Let an induced seven-vertex core be $K_7-E(F)$, where the missing graph
$F$ is one of $K_3$, $P_4$, or $P_3+K_2$. Its nonisolated vertices are
called tips. There are respectively three, four, or five tips and four,
three, or two universal core vertices, called centers.

Only degree at most eleven at the centers, and triangle-codegree at most
five on edges incident to those centers, are used here. No degree or
codegree cap elsewhere is needed for the local geometry or singleton
reductions. If an incident edge has codegree zero or one, it gives an
immediate reduction: delete a triangle-free edge, or pack its unique
triangle and select the other two edges. We may therefore assume all
actual incident edges have codegree at least two.

Two centers already have five common neighbors inside the core. Thus no
exterior vertex can meet both, and exterior neighborhoods of different
centers are pairwise disjoint. Fix a center $c$. Its six core neighbors
leave at most five exterior neighbors. Use five padded exterior positions
and a graph $P$ among them. Each tip $t$ has

$$
5-d_F(t)
$$

internal common neighbors with $c$, so its exterior contact mask $A_t$
has size at most $d_F(t)$. Other center vertices have no exterior contact
in this site. Hence for exterior position $v$,

$$
\mathrm{codeg}_G(c,v)=d_P(v)+|\{t:v\in A_t\}|.
$$

This total must be zero or between two and five. Zero represents an
absent padded position. In particular an isolated position in $P$ is
present if it has at least two tip contacts; an exterior component
disconnected from all tips is also included when its vertices have
degree at least two. No connectedness assumption is made.

These conditions specify the full link at $c$: a six-vertex $K_6$ with
the missing tip edges $F$, all active exterior positions, every contact,
and every edge of $P$. No triangle at the center is omitted. They are a
conservative domain when the parent proof has additional exclusions.

## Encoding and independent completeness check

The shape names and tip orders are fixed as follows:

```text
triangle:  01,02,12
path4:     01,12,23
path3edge: 01,12,34
```

The last name means $P_3+K_2$. A site tuple is the exterior graph mask
followed by one five-bit contact mask $A_t$ for each tip in that order.
Exterior graph bits are

```text
01 02 03 04 12 13 14 23 24 34
```

The producer first quotients $P$ by $S_5$ and then quotients the contact
masks by $\mathrm{Aut}(P)\times\mathrm{Aut}(F)$. The independent program
uses the reverse approach. It enumerates the multiset of five actual
tip-contact columns, each an $n$-bit mask, enforcing every tip's capacity.
It quotients those multisets by $\mathrm{Aut}(F)$ and then enumerates
all exterior graphs under the exact joint stabilizer of the contact
multiset. It maps each resulting site to the graph-first identifier for
comparison.

The stabilizer uses actual contact masks, not just their weights. A
permutation of exterior columns is allowed only when accompanied by a
tip automorphism that preserves the complete contact incidence. Equal
column cardinality alone does not justify interchanging columns.

Every site can first have its exterior columns sorted, then its contact
multiset normalized by a tip automorphism. The remaining graph equivalence
is exactly this stabilizer action. This proves that the contact-first
enumeration covers every joint orbit once. The code explicitly checks
duplicate freedom and orbit-stabilizer arithmetic.

| Missing graph | Centers | Contact orbits | Site types | Required positive exclusions |
|---|---:|---:|---:|---:|
| $K_3$ | 4 | 32 | 4,353 | 19 |
| $P_4$ | 3 | 113 | 22,472 | 11 |
| $P_3+K_2$ | 2 | 182 | 32,175 | 24 |
| Total | | | 59,000 | 54 |

Before tip-automorphism quotienting there are 99, 199, and 414 contact
multisets respectively. The corresponding labelled admissible site
counts are 2,107,229; 4,609,019; and 10,083,309. The original audit found
exact agreement with every producer domain tuple, not just the counts.

## Frozen required exclusions and actual certificates

[required-singletons.json](required-singletons.json) is the frozen list
of 19, 11, and 24 tuples selected by the parent mixtures. This package
does not verify that the mixtures require only those tuples; that is a
separate arithmetic prerequisite. It verifies that every frozen tuple
belongs to its complete local domain and has a valid ambient reduction.
No blanket pruning of the other 58,946 types is used.

For a full link $L$ at $c$, a certificate consists of an edge-disjoint
triangle packing $R$ in $L$, a matching $M$ in $L-E(R)$, and a vertex
set $Q$ covering $E(L)\setminus(E(R)\cup M)$, with

$$
|R|+|Q|\leq|M|.
$$

In the ambient graph set

$$
S=R\cup\{cab:ab\in M\},\qquad
X=E(R)\cup M\cup\{cq:q\in Q\}.
$$

The matching prevents repeated center spokes, and $M$ avoids $E(R)$,
so the packing is edge-disjoint. Every triangle at $c$ is covered by a
selected link edge or a spoke to $Q$. Every packed edge outside the
center is selected, and

$$
|X|-2|S|=|R|+|Q|-|M|\leq0.
$$

This is a standard [Puleo reduction](https://doi.org/10.1016/j.ejc.2015.03.006)
toward [Tuza's inequality](https://doi.org/10.1007/BF01787705). Equivalently,
mark all edges at $c$ to obtain a nonempty edge reduction. Arbitrary
external triangles on a packed link edge do not affect extension,
because that edge was selected in $X$. Thus no unseen edge is assumed
absent and no cap on edges away from the centers is used.

[singleton-certificates.json](singleton-certificates.json) supplies all
54 literal triangle, matching, and cover lists. The checker reconstructs
the full link and actual ambient cone for each, then directly verifies
triangle existence, packing disjointness, coverage, the outside-edge
condition, and the budget. It does not accept a stored solver status.

There are 53 ordinary certificates with $R=\varnothing$. The sole
augmented type is

```text
shape=path3edge, exterior graph=0, contacts=(1,3,2,4,4).
```

Its full link has order nine. In the certificate labels one may take

$$
R=\{013\},\qquad
M=\{02,16,37,48\},\qquad
Q=\{2,4,5\}.
$$

Thus $|R|+|Q|=4=|M|$, giving five ambient packed triangles and ten
selected edges. This certificate is checked literally along with the
ordinary ones.

## Labels and offline read-only replay

Let $n$ be the number of tips and $s=7-n$. In a literal link certificate,
the other centers have labels $0,\ldots,s-2$, followed by the tips in
their fixed order at labels $s-1,\ldots,5$. Active exterior positions
are appended starting at label six, in exterior position order; absent
positions are omitted. The ambient cone center is a new vertex whose
label is the link order. The stored graph6 is independently reconstructed
from the site tuple and these conventions.

Run from this directory:

```sh
python3 check.py
```

Only the Python 3 standard library is required. The default independently
reconstructs all three domains and checks every frozen positive
certificate. It is fully offline and read-only, with no producer or
scratch dependency.

For fresh matching-first reconstruction of all 54 positives:

```sh
python3 check.py --rediscover-singletons
```

This additionally requires a C++17 compiler named `c++`; compilation
occurs in a temporary directory. The producer uses cover-first forced
matching completion, while [singletons.cpp](singletons.cpp) independently
enumerates triangle packings and matchings, then finds a minimum cover
of the remaining edges by edge branching. Every newly found certificate
is checked again as an actual ambient packing and cover.

[recorded-run.json](recorded-run.json) records this stronger replay,
counts, and source/data hashes. Use `--output PATH` to save a new result
or `--export-domains PATH` to export every canonical type. Optional
`--compare-scratch PATH` compares the three producer domain files and
the frozen required tuple file. Those developer inputs are never
required by the default replay. Only explicit export/output options
request persistent writes.

The review is independent reconstruction after reading the proposed
arguments, rather than blind review or human review. It covers the
complete local geometry/domains and the 54 positive exclusions. It
does not certify site price arithmetic, identify weighted-mixture
failure tuples independently, prove the averaged global inequalities,
or verify a full graph-class theorem. No Lean/Rocq proof, priority
claim, git action, or external action is made.
