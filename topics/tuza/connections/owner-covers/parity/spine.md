# A tree of pair constraints and one triangle prevent fair leg payments

26 December 2026 UTC. [Reviewed](review.md) obstruction for [Tuza issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). No Lean or Rocq verification. This concerns the [pure type-one question in AI Math Experiments, TUZA-18](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/problems/TUZA-18/notes/apex_type1_gate.md). That question and Tuza's conjecture remain open.

## Statement

Fix a maximum packing of $k$ edge-disjoint triangles in a finite simple graph. Call a packed triangle an owner, its edges packed and all other edges unused. In the pure type-one question every owner has another triangle meeting the packing in just one edge, and all such pages on this owner use the same edge, its base. The owner's other two edges are its legs. After buying every base, we seek at most $k$ legs meeting all remaining triangles. Here pages are defined by the packing itself, before any unit deletion.

The remaining triangles each contain two or three legs. A **pair graph** on the $2k$ legs joins the two legs of every remaining triangle with one unused edge. The other remaining triangles are triples. One way to meet the budget would be to find a distribution on leg covers paying each leg with probability at most $1/2$. Indeed every cover in the distribution would meet every pair and triple, and the expected number of purchases would be at most $k$.

**Theorem 1.** For every even $r\ge4$ put $k=r+3$ and $2L=r+4$. There is a graph and maximum packing as above with these properties.

* Every owner has just one page. The pair graph is a tree together with isolated vertices. There is exactly one triple.
* The minimum number of legs covering every pair and triple is $L+1\le k$.
* Among all distributions on such covers the smallest possible maximum probability of buying an individual leg is

$$
\frac{L+1}{2L+1}>\frac12.
$$

Thus the obstruction concerns the extra requirement of fair individual payments. In particular it precludes two covers assigning each leg to just one cover. It allows more flexible payments across either owners or covers.

## 1. Construction

Use distinct vertices $v_0,\ldots,v_r$, $t_0,\ldots,t_r$, and $z,x,a,b$. Write $v=v_0$, $s=v_r$, $d=t_r$. In the table $p:qr[u]$ means the packed owner $pqr$, with legs $pq,pr$, base $qr$ and page $qru$.

| Owners with pages | Range |
| --- | --- |
| $v_i:z t_i[x]$ | $0\le i\le r$ |
| $s:va[b]$ | One owner |
| $s:xb[d]$ | One owner |

Take the union of the indicated triangles and add the unused edges $v_{i-1}v_i$ for $1\le i\le r$. The owner triangles are edge-disjoint. The indicated page sides outside their bases are unused, with some sharing allowed.

The neighbors of $z$ are exactly all $v_i,t_i$ and $x$. Their induced edges consist of the $v_it_i$, $xt_i$, the path edges $v_{i-1}v_i$, and $sx,sv$. Hence the triangles through $z$ are exactly the indexed owners and pages, the triangles $zv_{i-1}v_i$, and $zsx,zsv$.

Outside $z$ every triangle belongs to one of the two four-cliques on $absv$ and $bdsx$. Indeed for $i<r$ the neighbors of $t_i$ outside $z$ are $v_i,x$, which are nonadjacent in the original graph. After excluding these $t_i$, the path's internal vertices belong to no triangles, since only the ends of the path have further neighbors and $r\ge4$. On the remaining six vertices the two cliques share $bs$ and there are no edges from $\lbrace a,v\rbrace$ to $\lbrace d,x\rbrace$.

A packing has at most $\lfloor(2r+3)/2\rfloor=r+1$ triangles through $z$. It has at most two elsewhere because any two triangles in a four-clique share an edge. The displayed $r+3$ owners therefore give a maximum packing.

The triangle lists show that each owner has exactly its stated page. There are both kinds of hinges in the terminology of the [mixed two-leg result](../../packing-units/interactions/two-leg/README.md). The pair joining the apex $v_i$ to its page tip is absent for $i<r$. The last three owners in the order $s:zd[x],s:va[b],s:xb[d]$ have leg hinges $sx,sb,sd$ respectively.

These owners also have type 2 in the [residual numbering](../../packing-units/interactions/expansion.md). Indeed the only four-cliques are the two listed off $z$ and $zdsx$, since $dsx$ is the only triangle in the neighborhood of $z$. None extends to a five-clique. Each has four packed edges, so none is a unit. Deleting all exceptional owner edges therefore leaves just the unused edges, and all the stated pages are ordinary.

## 2. The remaining constraints

Read the following list as a path on leg vertices, numbered from $0$ through $2L$.

$$
v_0z,\quad v_1z,\quad\ldots,\quad v_rz,\quad sx,\quad sd,\quad sb,\quad sv.
$$

Each consecutive pair is required. The first $r$ come from the added path edges. The last four come from $zsx,dsx,bsd,bsv$. The only other pair is $sb,sa$ from $abs$. All other vertices of the pair graph are isolated. The triangle $zsv$ gives the unique triple at indices $0,r,2L$, all even.

For example, $r=4$ gives seven owners and a spine on nine vertices. The minimum pair payment on the spine consists of the four odd indices. It also meets the extra leaf edge. The three-leg triangle then has no payment.

## 3. Cost and sharp probability

A path on $2L+1$ vertices has a unique minimum cover, the $L$ odd indices. Indeed the complement of a cover of size at most $L$ contains at least $L+1$ nonconsecutive indices. They have to start at zero, end at $2L$ and be spaced by two. Since the corresponding cover misses the triple, every full leg cover has at least $L+1$ purchases on the spine alone.

Buy all odd indices and also index zero. This covers the triple as well as the extra edge, since $sb$ has index $r+3$ which is odd. Thus the minimum leg cost is exactly $L+1$. The component on the spine and the extra leaf has $2L+2$ legs, so a cheapest payment uses half of that component.

In any distribution on full leg covers, summing the marginal purchase probabilities on the spine gives at least $L+1$. At least one marginal is therefore at least $(L+1)/(2L+1)$. For equality, temporarily add an edge joining the two ends of the spine. The preceding choice of $L+1$ indices covers this odd cycle. Choose uniformly among its $2L+1$ cyclic rotations. Each choice hits the original path and at least one end, so it also hits the triple. Buy $sa$ precisely when $sb$ is absent, and never buy an isolated leg. Each spine vertex has marginal $(L+1)/(2L+1)$ and the extra leaf has marginal $L/(2L+1)$. This proves Theorem 1. $\square$

At $r=4$ the optimal maximum marginal is $5/9$. An alternate way to see failure at $1/2$ is that each required pair would have exactly one paid leg almost surely. Payments must alternate along the entire path, making all three even positions of the triple agree. To cover the triple those three would have to be bought with certainty.

## 4. When arbitrary distributions suffice

There is a short exact test explaining why the one triple is decisive. This part works for arbitrary pairs and triples of positions. Say that a **fair cover law** is a probability distribution on covers with every position bought with probability at most $1/2$. The law may be assumed to have all marginals exactly $1/2$. Indeed whenever a marginal is smaller we may randomly add that position on outcomes missing it, up to the desired marginal. Adding a position never breaks a cover.

**Proposition 2.** For just pairs and at most one triple, a fair cover law exists exactly when the pair graph is bipartite and the triple, if present, is not entirely on one side of one connected component.

More generally, discard triples that meet both sides of a component. Suppose each remaining triple meets at most two components. The following test is necessary and sufficient.

1. Require bipartiteness of the pair graph. Include each isolated vertex as its own component.
2. In each component choose a reference bipartition. Reject any remaining triple confined to one side of one component.
3. Use a bit for each component to indicate which side is paid. For each remaining triple on two components require that exactly one of its two indicated sides be paid. Accept precisely when the resulting binary parity equations are consistent.

**Proof.** After equalizing the marginals, every pair has exactly one paid endpoint almost surely. This forces a bipartition and the selection of one entire side in each component. The two choices for that side are equally likely, including at an isolated vertex. A triple touching just one side cannot always be met. For a triple touching two sides in different components, each side is bought half the time. Their union must be bought with probability one, forcing the indicated choices to be opposite. This proves necessity.

Conversely choose the sides according to a solution, or according to its bitwise complement, each with probability $1/2$. All pairs and triples are met. When there is just one triple and it touches three components, choose two of its three sides to have opposite payment status before mixing with the complement. This proves the first assertion as well. $\square$

The restriction on how many components a triple meets matters. For example, the [six-vertex complete core](sources.md) permits fair payments even though two complementary covers do not exist.

[Source comparisons](sources.md) · [Family checker](spine.py) · [Affine coupling test](affine.md)
