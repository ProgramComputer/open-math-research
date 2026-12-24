# An exact obstruction to using deletion losses without the absolute slack

24 December 2026. [Independent agent-assisted review](review.md) passed. No formal verification. This gives no counterexample to Tuza. The numerical pairs here have a genuine simultaneous realization **up to constants**, and the chosen constants need not be possible in a single graph.

Use $t$ for triangle cover number and $p$ for edge-disjoint triangle packing number. As in the [terminal-set criterion](boundary.md), $C$ comprises all edges meeting a fixed nonempty terminal set, and $L$ consists of the edges induced on a boundary disjoint from it. Extra exterior vertices have no terminal neighbors. For $X\subseteq L$ put

$$
h(X)=\max_{K\subseteq L-X,\ K\ \text{triangle-free}}t(C\cup K).
$$

A local packing $P$ consists of edge-disjoint triangles of $C\cup L$. Write $S(P)$ for the boundary edges they use. Put

$$
\delta=\min_P\bigl(|S(P)|+h(S(P))-2|P|\bigr).
$$

## Numerical test

Use two integer tables $t_X,p_X$ standing for the exterior cover and packing numbers after deletion of $X$. Impose these requirements.

* Their losses $t_\varnothing-t_X$ and $p_\varnothing-p_X$ are simultaneously realizable on the prescribed boundary, with unspecified additive constants.
* $0\le p_X\le t_X\le 2p_X$ for every $X$.

Compute the glued values by

$$
T=\min_{X\text{ legal}}\bigl(t_X+|X|+t(C\cup(L-X))\bigr),
\qquad
N=\max_P\bigl(|P|+p_{S(P)}\bigr).
$$

Here legal means $L-X$ triangle-free. For an actual exterior these are exact. Any cover of the whole graph yields its legal boundary trace $X$, an exterior cover off $X$ and a local cover on the remaining terminal edges. Conversely buying $X$ and combining the two residual covers suffices. For packing take the local triangles using terminals, permitting boundary-only triangles on either side. No packed edge is reused. The formulas apply without assuming the graph satisfies Tuza.

**Theorem.** The largest possible $T-2N$ under this numerical test is exactly $\delta$. The losses in a maximizing pair can be realized in arbitrarily high minimum edge codegree. If Tuza holds on all subgraphs of the boundary, the realizing exterior can be required to satisfy Tuza on every edge subgraph.

**Upper bound.** For every $S$ the losses are realizable, so some legal $X\supseteq S$ has $t_X+|X\setminus S|=t_S$ by condition 2 of the [simultaneous characterization](joint.md). Thus $T\le t_S+|S|+h(S)$. For $S=S(P)$ use $N\ge |P|+p_S$ and $t_S\le 2p_S$, then minimize over $P$.

**Attainment.** Take an arbitrarily large integer $A$ of the same parity as $\delta$ and define

$$
t_X=A-|X|-h(X),
\qquad
p_X=\max_{R\text{ packing in }L-X}\left(|R|+\left\lceil t_{X\cup E(R)}/2\right\rceil\right).
$$

Increasing $X$ by one element decreases $h$ by zero or one, by deleting that edge from a maximizing triangle-free subgraph. Thus $t$ decreases by zero or one. For $X$ legal, $h(X)=t(C\cup(L-X))$. For arbitrary $S$ the maximizing triangle-free subgraph in $h(S)$ is $L-X$ for a legal $X\supseteq S$. Hence $t_X+|X\setminus S|=t_S$, the cover condition.

The empty packing gives $t_X\le 2p_X$, and $0\le p_X\le t_X$ follows by taking $A$ large since the graph on $L$ is fixed. The packing table is nonincreasing under deletion by monotonicity of the cover table. It drops by at most one per edge. Indeed if a maximizing $R$ uses that edge, discard its one incident triangle. The new deletion set including the remaining packed edges is a subset of the old one. If $R$ does not use the edge the ceiling can drop by at most one. Finally, any prescribed triangle in $L-X$ can be appended to the maximizing choice for the entry obtained by deleting its three edges. This gives the required drop of at least one for a boundary triangle. All loss conditions in the simultaneous characterization now hold.

The cover formula gives $T=A$. The packing formula reduces to

$$
N=\max_P\left(|P|+\left\lceil t_{S(P)}/2\right\rceil\right)
=\left\lceil\frac{A-\delta}{2}\right\rceil.
$$

Indeed the extra boundary packing in the definition of $p_{S(P)}$ can be incorporated into $P$, and choosing that extra packing empty gives the converse bound. The selected parity proves attainment.

**Consequences.** This is the exact limit of using all possible joint loss data together with the individual exterior Tuza inequalities while ignoring the slack required to realize those data. It does not exclude an argument deriving a lower bound on the slack of realizations, or applying minimality to deeper exterior deletions. In particular, one must not construe attainability in this test as graph realizability at the specified absolute values.

## A terminal with all proper local deletions passing

Even requiring all proper deletions of the known edges to satisfy the glued inequality need not suffice. Put $C$ equal to the spokes of a single terminal with nine neighbors $0,\ldots,8$. Take the cyclic blow-up of $C_5$ on the independent parts

$$
\lbrace 0,1\rbrace ,\ \lbrace 2,3\rbrace ,\ \lbrace 4,5\rbrace ,\ \lbrace 6,7\rbrace ,\ \lbrace 8\rbrace .
$$

[Mathematics Distributed Systems, §§1 and 4](https://mathematics.distributed.systems/problems/open-tuza-triangle-packing.html) already reports the weak König–Egerváry obstruction on this starting blow-up and a different 14-edge link. We use the following modification to study the two losses simultaneously. Remove edges $34,35$. The resulting link $L$ has 14 edges, is triangle-free and has minimum degree two. Write $m(X)$ for ordinary matching number and $c(X)$ for ordinary vertex cover number. Its matching number is four. After deleting any matching from it, the vertex cover number is five. Every proper edge subgraph $F$ admits a matching $M$ with $c(F-M)\le |M|$. The exhaustive [local check](localcheck.py) verifies these facts with integer bit sets. It lists all 199 matchings, then checks all 16,384 edge subsets. For ordinary cover numbers it lists all vertex sets, assigns their sizes to the sets of edges they hit, and propagates minima downwards over all edge subsets. Run `python3 localcheck.py` with Python 3.10 or newer, without optimization flags.

For any large integer $r$ put

$$
t_X=2r-m(X),\qquad p_X=r-\lfloor m(X)/2\rfloor .
$$

These tables satisfy the numerical test since both losses are monotone unit-increment functions vanishing at the empty set. All boundary sets are legal. The single-terminal cover number on the remaining rim is $c(L-X)$. For a maximum matching $M$ in $X$ one has

$$
|X|-m(X)+c(L-X)\ge c(L-M)=5,
$$

by buying one endpoint per edge of $X-M$. Thus $T=2r+5$, with equality at $X=\varnothing$. A local packing is exactly a matching $M$ in $L$ and gains $|M|-\lfloor|M|/2\rfloor$ over $r$, so $N=r+2$. The numerical deficit is one.

Delete any nonempty set of known edges. Let $W$ be the deleted rim edges. The active link $F$ consists of the surviving rim edges whose two spokes remain. It is a proper edge subgraph of $L$ since $L$ has no isolates. Choose a matching $M\subseteq F$ with $c(F-M)\le |M|$. Buy $M$ and use the remaining exterior cover and a spoke cover for $F-M$. Pack the terminal triangles on $M$ together with the remaining exterior packing. These choices give

$$
T'\le |M|+t_{W\cup M}+c(F-M)\le 2(|M|+p_{W\cup M})\le 2N'.
$$

The tables also inherit the expected one-edge deletion rule after gluing, so each single deletion gives $T'=2N'=2N$. One way to see the rule is to use an actual simultaneous realization up to its two shifts. Every glued cover value shifts by the same constant, and likewise every glued packing value, even after further deletions of known edges. Thus single-edge changes in the tables are single-edge changes in a graph.

**What is missing.** The tables set the initial exterior slack to zero. Every actual exterior with these losses has whole-graph slack equal to its exterior slack minus one. Thus showing that each such realizing exterior has positive slack would exclude this particular obstruction. The realization proof achieves large slack. It supplies no lower bound across realizations.
