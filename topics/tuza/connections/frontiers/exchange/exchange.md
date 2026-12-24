# A simultaneous matching and cover criterion by matroid exchange

24 December 2026. Argument for [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), [Independent agent-assisted review](review/review.md) passed. No Lean or Rocq verification. No priority claim.

**Question.** [Zsolt Tuza, 1990, published abstract](https://doi.org/10.1007/BF01787705) asks whether $\tau(G)\le 2\nu(G)$ for every finite simple graph $G$. Here $\tau$ counts edges in a smallest triangle transversal and $\nu$ counts triangles in a largest edge-disjoint packing. The general question remains open.

**Main implication.** Fix any vertex $u$. Write $H=G-u$ and $L=G[N(u)]$. On sets of edges $X\subseteq E(L)$ put

$$
a(X)=\tau(H)-\tau(H-X),\qquad b(X)=\nu(H)-\nu(H-X).
$$

If $\tau(H-X)\le 2\nu(H-X)$ for all $X$, if $a$ is submodular and if $b$ is supermodular, then $G$ satisfies Tuza's inequality. There is no restriction on $L$. Thus in a graph failing with the fewest edges, **at every nonisolated vertex** either cover loss fails submodularity or packing loss fails supermodularity. The two hypotheses can be relaxed as described below.

This tests the exterior functions on the *rim edges*. A different test studies projected packing vectors on terminal spokes. Those vectors fail a two-row exchange test in every hypothetical minimal counterexample as shown in the existing [two-terminal argument](https://github.com/ProgramComputer/open-math-research/tree/research/topics/tuza/star-exchange). In the present argument a packing exchanges only one edge of a matching in $L$. The exterior can change its entire packing.

## Abstract matching lemma

Let $L$ be a finite simple graph and $r$ the rank function of a matroid on its edges. Let $\mathcal C$ be a collection of nonempty sets of edges, called forbidden sets. For $D\subseteq E(L)$ define $d(D)$ as the greatest number of sets $C_1,\ldots,C_t$ from $\mathcal C$ contained in $D$ such that each $C_i$ contains an edge outside the union of its predecessors. The empty sequence is allowed. Suppose that whenever $d(D)>0$,

$$
2r(D)\ge |D|+d(D). \tag{1}
$$

Then some maximum-cardinality matroid-independent matching $M$ in $L$ has the following property. The edges $R$ with neither endpoint on $M$ contain no member of $\mathcal C$.

**Proof.** Use all maximum-cardinality independent matchings as states. An edge with neither endpoint on the matching is exposed. Whenever $C\in\mathcal C$ consists of exposed edges in a state $M$, permit the following moves. For any $e\in C$ the set $M+e$ is dependent by maximal cardinality. For each $f$ other than $e$ in its unique matroid circuit, exchange $f$ for $e$. This gives another state because $e$ was exposed. The circuit assertion follows from matroid circuit elimination and independence of $M$. If $e$ is a loop there is no such move for $e$.

Choose a strongly connected component of this finite directed graph of states with no moves leaving it. Suppose that every state in it has a forbidden set of exposed edges. Let $D$ consist of all edges in any such exposed forbidden set in the component, and all edges removed by any move there. Every edge of $D$ is exposed in some state. In particular a removed $f$ has both endpoints free after the exchange. Every matched edge outside $D$ is fixed throughout the component. Its endpoints therefore miss every edge of $D$.

At any state $M$ in this component, $M\cap D$ is a basis of $D$. Indeed each inserted edge is spanned by $M\cap D$ at the state preceding the move, since every other edge of its fundamental circuit is eligible for removal and hence in $D$. A move preserves the cardinality and span of $M\cap D$. Strong connectivity makes this span constant. It contains all edges removed and every edge occurring in an exposed forbidden set, including matroid loops. Write $q=r(D)=|M\cap D|$.

Fix a state $M_0$. Consider the nonempty edge components of the ordinary graph with edge set $D$. Let $t$ count those on which $M_0$ is perfect. A connected component on $n$ vertices has at least $n-1$ edges. It therefore contributes at most one to $2q-|D|$ if perfect, and at most zero otherwise. At least one component has an exposed edge at $M_0$, hence at least two free vertices and contribution at most $-1$. Consequently

$$
2q-|D|\le t-1. \tag{2}
$$

Take a directed walk inside the component of states that visits every state and ends at $M_0$. Each of the $t$ perfect graph components was imperfect somewhere on this walk, since every edge of $D$ is exposed somewhere. Order those graph components $B_1,\ldots,B_t$ by the last move at which each became perfect. The move filling $B_i$ inserts an edge $e_i$ in it and removes an edge outside it. Just before this move, the only free vertices there are the two ends of $e_i$. Since the graph is simple, only $e_i$ can occur there in the exposed forbidden set $C_i$ authorizing the move. All earlier $B_j$ remain perfect at this time, so $C_i$ misses them. Thus the sequence $C_t,\ldots,C_1$ has a fresh edge at each step, witnessed by $e_t,\ldots,e_1$ respectively. In particular $d(D)\ge t$. Also $d(D)>0$ by the initial supposition. Equations (1) and (2) now contradict each other. This proves the lemma.

## Applying the lemma

Put $s=2\nu(H)-\tau(H)\ge0$ and define

$$
\ell(X)=\max\lbrace 0,|X|-a(X)-s\rbrace .
$$

A cover of $H$ containing all of $X$ has minimum cost $|X|+\tau(H-X)$. Thus $\ell(X)=0$ exactly when some such cover costs at most $2\nu(H)$. Use all inclusion-minimal sets with $\ell(X)>0$ as $\mathcal C$. The function $\ell$ is integral and nondecreasing because a single edge deletion changes the cover number by at most one.

If $a$ is submodular then $|X|-a(X)-s$ is nondecreasing and supermodular. Truncation from below at zero preserves these two properties. Indeed its marginal increase when adding an edge is the smaller of its old marginal increase and its truncated final value. Both quantities are nondecreasing with the starting set. Consequently $d(D)\le\ell(D)$ for every $D$. Each forbidden set in such a sequence has a proper intersection with the union of its predecessors, on which $\ell=0$. Supermodularity therefore increases $\ell$ by at least one on taking the union at each step.

If $b$ is supermodular, $r(X)=|X|-b(X)$ is a matroid rank. It is integral, submodular, zero at the empty set and increases by zero or one with each new edge. For completeness, sets of full cardinality rank are hereditary by the unit bound. If a smaller full-rank set could not add any member of a larger one, submodularity would give the same rank for their union as for the smaller set, contradicting monotonicity. A maximal independent subset of any set spans it by the same argument.

For $d(D)>0$, the exterior inequality on $H-D$ gives

$$
d(D)\le\ell(D)=|D|+\tau(H-D)-2\nu(H)
\le |D|-2b(D)=2r(D)-|D|.
$$

Apply the lemma. Since $b(M)=0$, a maximum packing of $H$ avoids $M$. Append the triangles from $u$ to the edges of $M$. All uncovered rim edges $R$ have $\ell(R)=0$, so take a cover of $H$ costing at most $2\nu(H)$ containing $R$. Add the $2|M|$ spokes from $u$ to endpoints of $M$. Every triangle at $u$ is covered and the budget proves the claim.

**Relaxations.** Retain supermodularity of $b$. To relax submodularity of $a$ it suffices that $\ell$ be supermodular, or just that $d(D)\le|D|-2b(D)$ whenever $d(D)>0$. In place of the supermodularity hypothesis on $b$, one can instead give a matroid rank $r$ satisfying (1) for which $\max_M r(M)\le\max_M(|M|-b(M))$, both maxima over matchings. The first maximum equals the largest independent matching size by taking a basis in each matching. The second equals $\nu(G)-\nu(H)$ by splitting packings at $u$. In particular it suffices that $r(M)\le |M|-b(M)$ on matchings and $r(D)\ge |D|-b(D)$ on sets containing forbidden sets when $d\le\ell$. These relaxations need no global submodularity or supermodularity assumption.

**Why this differs from applying matching theory alone.** The sink argument ensures an exposed edge set that can be bought simultaneously in the exterior budget. The graph components considered in (2) refer to the union of all available moves, not a fixed matching. The one-edge support of the destination of a last filling move uses the simplicity of $L$. A multigraph could give several parallel exposed edges on the same two free vertices.
