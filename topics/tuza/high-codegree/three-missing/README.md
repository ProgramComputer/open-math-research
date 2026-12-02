# At most six edges among five common neighbors

**Theorem.** Let $G$ be an edge-minimal counterexample to Tuza’s triangle packing–covering inequality with maximum degree at most eleven and at most five triangles per edge. The five common neighbors of an edge in five triangles span at most six edges.

The [six-clique theorem](../six-clique-incidence/README.md) makes the common graph four-clique-free. The [seven-vertex matching reduction](../seven-minus-matching/README.md) bounds its size by seven edges. We eliminate all three remaining seven-edge configurations. The proof allows arbitrary edges between the exterior neighborhoods and allows a tip to have several exterior common neighbors with a center. **Lean or Rocq verification is ⬜ None.** The full book-five graph class remains open. [Tuza’s statement](https://doi.org/10.1007/BF01787705) · [Puleo’s reduction lemma](https://doi.org/10.1016/j.ejc.2015.03.006) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/343)

**Graph-wide consequence.** Every edge of such a counterexample belongs to at most six four-cliques. Each four-clique containing an edge corresponds to an edge between two of its common neighbors. When there are five common neighbors the theorem applies, and when there are at most four there are at most six pairs. Summing at a vertex $v$ counts each four-clique through it three times, so its link $G[N(v)]$ contains at most $2d(v)$ triangles. Summing over all graph edges counts each four-clique six times, giving at most $|E(G)|$ four-cliques in total.

## Which blocks remain

If the common graph has seven edges, its complement has three edges on five vertices. Up to isolated vertices, these form a triangle, a three-edge path, a two-edge path together with a separate edge, or a three-leaf star. This follows by considering the first component with two adjacent edges and placing the third edge. There cannot be three disjoint edges on five vertices. In the star case the remaining four vertices form a clique in the original common graph, which has already been excluded. Adjoining the endpoints of the original edge in each other case gives a seven-vertex block $J$ missing the edges of exactly one of the three listed graphs.

Call the vertices adjacent to all six others in $J$ centers and the other vertices tips. The three missing-edge graphs give respectively $s=4,3,2$ centers. Each edge between centers already has five common neighbors in $J$. Their exterior neighbor sets $W_i=N(i)\setminus V(J)$ are therefore pairwise disjoint and each has size at most five. If tip $b$ has degree $d_b$ in the missing-edge graph, the edge $ib$ has exactly $5-d_b$ common neighbors in $J$. Consequently the set $P_b$ of its common neighbors exterior to $J$ has size at most $d_b$. This set lies in $W_i$ and depends on $i$.

## A local packing and cover

Mark all block edges incident with a center. Each interior template specifies an edge-disjoint packing $S_0$ of block triangles and a set $X_0$ of block edges covering every block triangle on a marked edge. Require that every spent edge between tips be selected in $X_0$. For a given center $i$, let $F$ be the tips whose spokes to $i$ are free of $S_0$, and let $B$ be the tips whose spokes are unselected in $X_0$.

Choose any matching of free tips in $F$ to exterior parents $p\in P_b$. Pack each triangle $ibp$ in this matching and select its edge $bp$. The matching prohibits reuse of a tip spoke or an exterior spoke. Write $T$ for its matched parents. For every $b\in B$ require the spoke $ip$ for every $p\in P_b$, with the sole exception of the contact $bp$ chosen at that particular tip. Let $Q$ be the union of these required parents. A matched tip with several parents can still impose requirements on all its other parents.

Put $D=G[W_i]$. Marking all the exterior spokes at $i$ allows an edge-disjoint triangle packing $A$ in $D$, a matching $M$ in $D-E(A)$ avoiding $T$, and a vertex set $V\supseteq Q$ covering the other edges of $D$. Pack $A$ and the triangles $iuv$ for $uv\in M$. Select all their edges in $D$ and the spokes $iv$ for $v\in V$. The entire contribution to $|X|-2|S|$, including the previously chosen contact triangles, is

$$
-|T|+|A|+|V|-|M|.
$$

Leaving the exterior spokes unmarked gives the alternative

$$
-|T|+|T\cup Q|-\nu_m(D[Q\setminus T]).
$$

Here one selects the spokes to $T\cup Q$, packs a maximum matching in the indicated induced graph coned to $i$, and selects the matching edges. Each spent unmarked edge is selected. Minimize over the first matching of tips and parents and the two alternatives. Denote the resulting local cost by $c(F,B;D,(P_b))$.

All packed edges at distinct centers are disjoint since the $W_i$ are disjoint and contact triangles use center-specific tip spokes. A tip–parent edge cannot occur at another center. Edges between the $W_i$ cannot complete a triangle with a center. Every triangle using a marked block edge either lies inside the block or is a contact triangle already covered by the construction. A triangle on a marked exterior spoke with two exterior vertices is covered by the full-star choice. Thus the local choices combine into a valid ambient edge reduction whenever their total cost plus $|X_0|-2|S_0|$ is nonpositive. The marked set always includes a center–center edge. [Reduction framework and extension to the whole graph](../six-clique-incidence/README.md#what-a-certificate-proves)

## Averaging and the strict bound

For each shape take the [displayed packings and selections](mixtures.json) with the indicated positive integer multiplicities. Choose a template proportionally to its multiplicity. Relabel its tips uniformly by an automorphism of the missing-edge graph and its centers by a uniformly chosen cyclic permutation. These are automorphisms of the block. No automorphism of the ambient graph is assumed.

Write $L$ for the product of the total template multiplicity and the tip automorphism group order. For a single possible site $z=(D,(P_b))$, compute the integer

$$
N(z)=\sum_{t,h} w_t\left(|X_t|-2|S_t|+\sum_{r=1}^s c(F_{trh},B_{trh};z)\right).
$$

The sum runs over templates $t$ and tip automorphisms $h$. The inner sum uses each center role once. For the actual $s$ sites $z_1,\ldots,z_s$, the average global deficit over all these choices is

$$
\frac{1}{sL}\sum_{i=1}^s N(z_i).
$$

Each interior contribution is repeated at every site and divided by $s$, giving it its correct multiplicity. The same tip relabelling is used across the entire block. Linearity of the average requires no independence between the actual sites. If each $N(z_i)<L$, the average deficit is strictly less than one. Every individual deficit is an integer, so at least one choice has deficit at most zero.

| Missing-edge graph | Templates | Total multiplicity | Tip automorphisms | Largest retained numerator | $L$ | Sites requiring a singleton |
|---|---:|---:|---:|---:|---:|---:|
| Triangle | 5 | 23 | 6 | 136 | 138 | 19 |
| Four-vertex path | 6 | 12 | 2 | 23 | 24 | 11 |
| Three-vertex path and a disjoint edge | 5 | 8 | 4 | 30 | 32 | 24 |

## Exhaustion of the sites

A spoke in at most one triangle admits an immediate reduction. Otherwise pad $W_i$ to five labelled positions with isolated unused positions. The spoke to position $p$ has exactly $d_D(p)+|\{b:p\in P_b\}|$ triangles. This sum is zero for a padded position and between two and five for every actual one. A padded position cannot increase a packing and may be removed from a chosen cover. Enumerate all graphs on five positions and all contact sets $|P_b|\leq d_b$, modulo permutations of the positions and tip automorphisms. The weighted sum is invariant under the latter because all tip automorphisms appear in it.

The three domains contain respectively 4,353, 22,472 and 32,175 types. The 54 exceptional types all have an ordinary single-center reduction or a reduction obtained by also packing triangles inside the link. The link at the center is the six-vertex block neighborhood, the specified contacts and $D$, with padding removed. Any matching in its residual edges gives triangles through the center. Selecting the edges of its internal triangle packing, the matching edges, and the spokes to a cover of the remaining link edges gives a full-star reduction whenever the cost is nonpositive. Fifty-three exceptions admit the matching-only construction and one uses internal link triangles. These are positive certificates. The remaining 58,946 types satisfy the strict averaged bound, which finishes the proof. [Exact output and exceptional inputs](results.json)

## Reproduction

From this directory run the read-only verifier with Python 3.10 or later and a C++20 compiler.

```sh
python3 verify.py
```

The [driver](verify.py) checks the core packings and selections, derives the averaging coefficients, and enumerates the domains. The [local evaluator](site-cost.cpp) tests all contact matchings, exterior packings, disjoint matchings and vertex covers using exact integers. It reconstructs a singleton reduction whenever the strict bound is insufficient. The compiler writes to a temporary directory.

Separate non-blind agent-assisted reviews checked the domains, singleton exclusions, local prices and weighted transfer. One generated the domains by fixing contacts before exterior edges and directly checked each of the 54 single-center certificates. The other reconstructed 1,167,016 winning local choices, recomputed the strict inequalities on all 59,000 types, and checked the averaging identity and ambient extension. Its 2,664 expanded template instances exercise the construction on 40 concrete scenarios. The proof of transfer above applies to all compatible sites. [Independent domain and singleton review](review-sites/README.md) · [Independent pricing and weighted transfer review](review-transfer/README.md)

```sh
python3 review-sites/check.py --rediscover-singletons
python3 review-transfer/check.py
```
