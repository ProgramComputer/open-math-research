# A seven-vertex block missing two disjoint edges

**Theorem.** Let a finite simple graph contain an induced seven-vertex subgraph $J$ obtained from $K_7$ by deleting two independent edges. The three vertices of $J$ incident with neither missing edge are its centers. Suppose each center has degree at most eleven in the graph and each of the fifteen **block edges** incident with a center lies in at most five ambient triangles. Then the graph has a nonempty edge reduction for Tuza’s inequality.

**Corollary.** In an edge-minimal counterexample with maximum degree at most eleven and book number at most five, the five common neighbors of any edge in five triangles induce at most seven edges. By the [six-clique theorem](../six-clique-incidence/README.md), those five vertices induce no four-clique. A graph on five vertices with at most one missing edge contains a four-clique. If exactly two edges are missing, they must be independent to avoid a four-clique. Adjoining the endpoints of the original edge then gives precisely $J$. This rules out the unique eight-edge possibility. The theorem permits arbitrary triangle counts on edges outside the block. The degree-eleven, book-five graph class remains open. **Lean or Rocq coverage is ⬜ None.** [Tuza’s original statement](https://doi.org/10.1007/BF01787705) · [Puleo’s reductions](https://doi.org/10.1016/j.ejc.2015.03.006) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

## One packing with three roles

Label the centers $0,1,2$. The four remaining vertices, called tips, are $3,4,5,6$, with missing edges $34$ and $56$. Mark all fifteen edges of $J$ incident with a center. Use the following five packed triangles and nine selected edges, writing $ij$ for an edge and $ijk$ for a triangle.

$$
S_0=\{012,035,046,136,145\},\qquad X_0=\{03,04,05,06,12,35,36,45,46\}.
$$

The packed triangles have disjoint edges. The four edges between tips are selected. Every internal triangle using two tips contains one of these four edges. A triangle using at least two centers meets $12$ or one of the four selected edges from $0$ to a tip. The interior construction therefore starts with $|X_0|-2|S_0|=-1$.

Call a center–tip edge *free* when the initial packing has not spent it. The three centers have the following roles.

| Role | Free center–tip edges | Unselected center–tip edges |
|---|---|---|
| 0 | None | None |
| 1 | None | All four |
| 2 | All four | All four |

For center $i$ write $W_i=N(i)\setminus V(J)$ and $D_i=G[W_i]$. The three sets $W_i$ are disjoint, since each edge joining centers already has five common neighbors in $J$. Each center–tip edge has four common neighbors in $J$, so the tip has at most one neighbor in $W_i$. Call this vertex its parent when it exists. Multiple tips may share a parent. There are at most five vertices in $W_i$.

## Completing one role

A local cost is the change in $|X|-2|S|$ beyond the initial construction. Choose contact triangles $ibp$ using a free center–tip edge $ib$ and its parent $p$. A tip and a parent can each occur at most once in this choice. Pack each chosen triangle and select its tip–parent edge $bp$. This gives a credit of one per triangle before accounting for exterior spokes. Let $T$ be the set of spent parents. For each *unchosen* contact triangle on an unselected center–tip edge, require its center–parent spoke $ip$ to be selected. Let $Q$ be the set of these required parents. The chosen triangles already meet their selected tip–parent edge.

Now choose one of the following completions.

- **Mark the exterior spokes at $i$.** In $D_i$ choose an edge-disjoint triangle packing $A$ and a matching $M$ avoiding $E(A)$ and all vertices of $T$. Pack $A$ and all triangles obtained by joining $M$ to $i$. Select $E(A)$, $M$, and all spokes to a vertex set $V\supseteq Q$ that covers $E(D_i)\setminus(E(A)\cup M)$. This part costs $|A|+|V|-|M|$.
- **Leave the exterior spokes unmarked.** Select spokes to $T\cup Q$. Pack the triangles at $i$ obtained from a maximum matching in $D_i[Q\setminus T]$ and select those matching edges. This costs $|T\cup Q|-\nu_m(D_i[Q\setminus T])$, with $\nu_m$ the matching number.

Subtract the number of chosen contact triangles from the cost of the chosen completion. Minimize over the choices to get $c_r(D_i)$ for role $r$, with the parent map understood. In each completion, selected edges include every spent unmarked edge and meet every triangle on a marked exterior spoke. A triangle using that spoke and a tip is covered by the initial selection, a chosen tip–parent edge, or a required spoke. A triangle on that spoke with two exterior vertices is covered by the full-star construction.

The only shared vertices available to different centers beyond the centers themselves are the four tips. The sets $W_i$ are disjoint, so no edge of $D_i$ or tip–parent edge belongs to two sites. Within each site the constraints on free tips, distinct parents and the matching guarantee edge-disjointness. Every triangle on a marked center–center edge lies in $J$. Every exterior triangle on a marked center–tip edge is one of its contact triangles. These facts give an ambient edge reduction as soon as the sum of the three local costs is at most one. In detail, deleting all marked and selected edges removes the local packing, and adjoining the selected edges to any cover of the remainder meets all triangles. [Edge reduction lemma](https://arxiv.org/html/2610.15269v1#S2)

## Why the local costs suffice

At each fixed site compute all three costs, including the two roles it will not ultimately play. The elementary local lemma gives either an immediate reduction or

$$
c_0(D_i)+c_1(D_i)+c_2(D_i)\leq1.
$$

Cycle the three assignments of the centers to the roles while keeping the tips fixed. Each center plays each role once. The sum of the three resulting *total* deficits is

$$
-3+\sum_{i=0}^2\big(c_0(D_i)+c_1(D_i)+c_2(D_i)\big)\leq0.
$$

At least one assignment has nonpositive deficit. The elementary local proof distinguishes at most four contacted exterior vertices and uses matching and vertex-cover bounds on graphs of order at most five. This proves the theorem without enumeration. A separate agent-assisted review checked the elementary argument, including the stronger block-edge hypotheses. [Elementary local proof](local-inequality.md) · [Independent paper review](review-transfer/analytic-verdict.md)

## Independent route through a finite local lemma

An exterior spoke in no triangle reduces by marking it and selecting nothing. For a unique triangle, mark the spoke, pack the triangle and select its two other edges. We can hence assume that each actual exterior spoke has codegree at least two. Pad $D_i$ to five positions with isolated vertices used by no tip. For each position $p$ its codegree as a neighbor of $i$ is exactly its exterior degree plus the number of tips using it. A zero sum identifies padding. Any matching or packing uses only actual vertices, and a padded position can be omitted from every selected vertex cover.

Enumerate the $2^{10}$ graphs on the five positions and the maps from the four tips to a position or absence. Quotient by arbitrary permutations of the five positions and by permutations of tips preserving the missing pairs. For each surviving type and role, enumerate the chosen contact triangles, all exterior triangle packings, all disjoint matchings and all candidate vertex covers. The unmarked option uses an ordinary matching on at most five vertices. The [standalone exact replay](verify.py) computes the histogram under the local theorem hypotheses and, separately, under the global book-five bound. [Local-theorem counts](local-hypotheses.json) · [Book-five counts](results.json)

| Sum of the three costs | $-4$ | $-3$ | $-2$ | $-1$ | $0$ | $1$ | $2$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Local theorem hypotheses | 5 | 10 | 94 | 384 | 518 | 488 | 4 |
| Every spoke in at most five triangles | 1 | 7 | 85 | 339 | 450 | 409 | 4 |

The full domain contains 1,503 types. Its book-five subdomain contains 1,295. Both have exactly the same four types with sum two. In each exception there are two isolated parents, each used by a pair of tips. The rest of $D_i$ is empty or a detached private triangle. To reduce the center in these four cases, name its two other center neighbors $x,y$ and the tips $a,b,c,d$, missing $ab,cd$. Mark the spokes of $i$ into the link component on these six vertices and the two parents $p,q$. Choose the following matching and vertex set in that component.

| Tip parents in order $a,b,c,d$ | Matching | Selected spoke endpoints |
|---|---|---|
| $p,p,q,q$ | $ap,bd,cq,xy$ | $a,b,c,d$ |
| $p,q,p,q$ | $cp,dq,xb,ya$ | $x,y,a,b$ |

Every link edge disjoint from the four indicated spoke endpoints belongs to the matching. Pack the four matching edges coned to $i$ and select those edges and the four indicated spokes. No edge joins the optional private triangle to the marked link component. Thus every triangle on a marked spoke is covered, every spent unmarked edge is selected and the budget is exactly eight. This disposes of all four exceptions.

## Verification

From this directory run the read-only producer with Python 3.10 or later.

```sh
python3 verify.py
python3 verify.py --bounded-spokes
```

Two non-blind agent-assisted reviews checked the calculation and its interpretation in the ambient graph. On the book-five subdomain the site review generated 593,219 labelled cases, reconstructed all 3,885 local role witnesses and checked the four exceptional reductions. The transfer review reconstructed the three-center packing and cover in explicit ambient graphs, including edges between exterior neighborhoods. [Independent site review](review-sites/README.md) · [Independent transfer review](review-transfer/README.md)

```sh
python3 review-sites/check.py
python3 review-transfer/review.py
```
