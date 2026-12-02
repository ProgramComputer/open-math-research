# An octahedral link next to a degree-eleven vertex

**Local reduction lemma; independent agent-assisted review passed.** No Lean or Rocq coverage is claimed. This lemma does not establish Tuza's conjecture for all graphs of maximum degree eleven.

## Precise statement

Let $G$ be a finite simple graph in which every edge belongs to at most four triangles. Suppose $x$ has link $K_{2,2,2}$ and $u\in N(x)$ has degree eleven and a connected link. Then either $\{u\}$ or $\{x,u\}$ is reducible in Puleo's sense: an edge-disjoint triangle packing $S$ and edge set $X$ satisfy $|X|\leq2|S|$, $X$ meets every triangle through the marked vertex set, and $X$ contains every packed edge with both endpoints outside that set.

There is no bound on degrees of vertices other than $x,u$ in this lemma. The construction removes only the marked vertices, whose complete neighborhoods are specified.

The lemma addresses the missing six-private-vertex case in the method of [Kandasamy, arXiv:2610.15269v1, Lemmas 3.5–3.7](https://arxiv.org/html/2610.15269v1#S3.SS2). Those lemmas handle the neighboring degrees eight through ten. The octahedral core and matching/cover strategy are inherited from that work; this computation and its direct cases concern the degree-eleven neighbor.

## Local parameters

Label $x=0,u=1$, let $w=2$ be the vertex opposite $u$ in the octahedron, and let $C=\{3,4,5,6\}$ induce $K_{2,2}$ with parts $\{3,4\}$ and $\{5,6\}$. Let $B=N(u)\setminus(C\cup\{x\})$, so $|B|=6$.

Every $c\in C$ has at most one neighbor in $B$: in the link at $u$, it already joins $x$ and its two cycle neighbors, and its degree is at most four. Each $b\in B$ has at most four neighbors in $B\cup C$, by the same codegree bound. Every component of $G[B]$ has a contact to $C$ because the link at $u$ is connected.

All triangles through $x$ or $u$ are contained in the thirteen vertices $\{x,u,w\}\cup C\cup B$. Edges between $w$ and $B$ are unspecified, but none can lie in such a triangle: $u$ does not join $w$, and $x$ does not join any vertex of $B$. They may therefore be omitted during certificate construction.

## Direct matching reductions

In the core, take

$$
S_0=\{035,046,136,145\},\qquad X_0=E(C)\cup\{01,02\}.
$$

These four triangles are edge-disjoint and these six edges cover all core triangles through $x,u$. Every packed edge outside the marked pair belongs to $E(C)$ and is selected.

If $G[B]$ has a perfect matching $M$, add its three triangles at $u$ to $S_0$. At most four vertices of $B$ have contacts to $C$. Choose a noncontact vertex $b$ and add to $X_0$ the matching edges and all six spokes to $B$ except $ub$. This gives seven triangles and fourteen cover edges. A triangle using the omitted spoke has its other private spoke selected; no contact triangle at $b$ exists. Every spent edge outside the pair lies in $E(C)\cup M\subseteq X$.

If $G[B]$ has matching number two and some maximum matching leaves two noncontact vertices $b,b'$ unmatched, omit both spokes. The unmatched vertices are independent, since otherwise the matching could be enlarged. This gives six triangles and twelve cover edges, with the same coverage and safety argument.

## The remaining finite configurations

For private matching number at most two, [octahedral_private.py](code/octahedral_private.py) enumerates each six-vertex private graph of maximum degree at most four up to isomorphism, then all $7^4$ possible contact choices, one per common vertex (no contact or one of six private vertices). It filters by the degree-at-most-four and connected-link conditions described above.

Among 39,552 retained patterns:

- 14,636 satisfy the two-unmatched-noncontacts reduction;
- 24,200 have a WKE link at $u$, with the exact matching/set test from [the subcubic argument](subcubic-links.md#2-exact-finite-classification);
- 716 remain.

For a WKE link, the matching/set construction gives a singleton reduction at $u$. The other 716 patterns have 56 orbits under automorphisms of the private graph and the eight symmetries of the common four-cycle. [octahedral_orbits.py](code/octahedral_orbits.py) computes these orbits by testing all private-vertex permutations for adjacency preservation and taking the smallest transformed contact tuple. The two earlier predicates are invariant under these permutations, so this quotient loses no residual pattern.

[octahedral_certificates.py](code/octahedral_certificates.py) found a pair reduction for **each of the 56 orbits**. The explicit graph, packing and cover for each representative are in [octahedral-pair-search.json](results/octahedral-pair-search.json). The largest packing has ten triangles and the largest cover has twenty edges. Certificates are checked directly against every triangle on the thirteen vertices, with particular attention to spent edges outside the marked pair. The randomized search is only a way to obtain witnesses: its failure would imply nothing, and its success is validated by the exact checks.

Relabel each certificate to the actual contact pattern. The specified neighborhood contains all marked triangles, and optional $w$–$B$ edges create none. Every packed edge outside the pair is selected, so arbitrary edges farther away cannot invalidate the reduction. This proves the local lemma subject to completeness of the finite graph/contact enumeration and the recorded exact certificate checks.

## Reproduction and limits

Use the source-pinned `geng` and Python requirements from the [topic README](README.md#reproduce-the-core-computation), then run:

```sh
python3 topics/tuza/code/octahedral_private.py --geng /absolute/path/to/geng --output topics/tuza/results/octahedral-private-screen.json
python3 topics/tuza/code/octahedral_orbits.py topics/tuza/results/octahedral-private-screen.json topics/tuza/results/octahedral-private-orbits.json
python3 topics/tuza/code/octahedral_certificates.py topics/tuza/results/octahedral-private-orbits.json topics/tuza/results/octahedral-pair-search.json --attempts 1000
```

The exact local reduction does not handle the general selected codegree-four edge when both endpoints have degree at least seven, nor codegrees five through ten. It eliminates a specific low-degree-neighbor obstacle. No claim of a full resolution, priority, formal verification, or verification of the external degree-ten theorem follows.

[Independent review](review/octahedral-independent-review.md) reconstructed the graphs and explicitly replayed reductions on all 111,448 admissible patterns. It independently covered every one of the 32,768 labeled six-vertex graphs when checking the generator class list. [Checker](review/octahedral-independent-check.py) · [Results](review/octahedral-independent-results.json). This is exact program-assisted verification, not Lean/Rocq coverage.
