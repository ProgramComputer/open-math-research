# Exact coupling of residual payments and a realizable obstruction

24 December 2026. Partial criterion and obstruction. [Independent agent-assisted review](review/README.md) passed. No formal verification.

## A binary coupling criterion

Apply the [pair theorem](proof.md) and the [two-mark lemma](triples.md). Use $W$ for the $h=n_2+2n_3$ unprescribed marks. For each residual three-owner demand retain only its positions in $W$, giving a set of two or three marks. Call this family $\mathcal H$. Each mark is a graph edge available for purchase.

Delete $j$ marks from $W$ by buying them and discard every demand they meet. Suppose the remaining marks can be labeled by two signs so that every remaining demand contains both signs. Both sign classes are integral covers of the remaining demands, so

$$
b\le j+\lfloor (h-j)/2\rfloor.
$$

With $m$ outside owners, the sufficient condition is $m+\lfloor(h+j)/2\rfloor\le\lceil r/2\rceil$. One way to find a labeling is to specify two positions on each surviving demand, then 2-color the graph of specified pairs. Conversely any valid labeling allows such a specification by taking unlike signs. On the subfamily with exactly two marks there is no choice of pairs.

This has a precise transport interpretation. Give each unbought mark a fair binary marginal, and minimize the expected number of missed demands over joint distributions of the purchase bits. A simultaneous labeling gives cost zero by coupling the labeling and its complement with equal probabilities. When there are only two-mark demands, zero is possible **only** for a bipartite demand graph. Indeed each required pair has expected sum one. A sum always at least one must equal one almost surely. An odd cycle cannot have its endpoints opposite along every edge. For demands of size three, a cost-zero coupling still yields a cover of size at most half the number of positions by averaging. The argument requiring opposite signs no longer follows from the marginals.

More precisely, when the demands are all pairs, the transport optimum equals half the minimum number of monochromatic edges over all vertex bipartitions of the demand graph. On each pair the probability of two zeros equals the probability of two ones by fairness. Therefore twice the expected cost equals the expected number of monochromatic edges, at least the deterministic minimum. The uniform coupling of a minimizing labeling and its complement gives equality. This proof uses one joint law and includes cycles.

## An exact cost with repairs

The same method handles triples and failed constraints without discarding an entire odd-cycle transversal. Give marks fair bits and charge both failures, once for an all-zero demand and once for an all-one demand. Let $f$ be the least possible expected total charge. Then

$$
b\le \left\lfloor\frac{h+f}{2}\right\rfloor.
$$

Indeed, a bit labeling and its complement give two covers after repairing every missed demand with any one of its marks. Their combined cost is at most $h$ plus the charge. Repeated purchases only decrease cost. As the charge is invariant under complement, a uniform mixture of a minimizing deterministic labeling and its complement attains its deterministic minimum, with the required marginals.

This is an exact transport computation. Put weight one on each constraint pair and weight $1/2$ on each of the three pairs in a constraint triple. Add weights on coinciding pairs. If $s$ is the number of constraints and $W_*$ the maximum weight of a cut on this graph, then

$$
f=s-W_*.
$$

A nonconstant triple has exactly two crossing pairs and contributes cut weight one. An explicit lower certificate for the joint transport cost is the constant $s-W_*$, since every labeling costs at least this much. Equivalently distribute this constant uniformly as unary dual potentials on the $h$ marks when $h>0$. Their sum is at most the cost pointwise, and the complementary optimum plan realizes equality. With no marks both sides are zero.

In particular, by combining the prescriptions and repairs, $2m+f\le n_1-n_3+1$ suffices for Tuza's inequality. This follows by substituting $h=n_2+2n_3$ in the bound for $b$ and using $2m+h+f\le r+1$. When $r$ is even, taking the floor removes the extra half. When $r$ is odd, the original saving is $\lceil r/2\rceil$. The obstruction below shows that even this exact, integral coupling can require nonzero repairs. It does not imply that the full payment budget fails.

## Every triangle-free demand graph occurs

Let $H$ be **any** finite simple triangle-free graph with vertices $1,\ldots,N$ and $M$ edges, numbered in either direction to fix the names below. Use distinct vertices $v,p,q$. For each $i$ introduce distinct fresh vertices $a_i,b_i,t_i,j_i,k_i$ and add all edges of three four-cliques

$$
X_i^+=\lbrace v,a_i,b_i,t_i\rbrace,\quad
B_i=\lbrace b_i,t_i,p,q\rbrace,\quad
C_i=\lbrace v,t_i,j_i,k_i\rbrace.
$$

For each edge $e=ij$ of $H$ introduce distinct fresh vertices $d_e,s_e,l_e,m_e$ and add the edges of two four-cliques

$$
Z_e^+=\lbrace a_i,a_j,d_e,s_e\rbrace,\qquad
L_e=\lbrace a_i,s_e,l_e,m_e\rbrace.
$$

Add no other edges. Pack the following triangles.

$$
v a_i b_i,\quad b_i t_i p,\quad v t_i j_i,\qquad
a_i a_j d_e,\quad a_i s_e l_e.
$$

The triangles are edge-disjoint and there is one per displayed clique. The only triangles outside these cliques are $v a_i a_j$ for $ij\in E(H)$. To see this, vertices $j_i,k_i,l_e,m_e$ have neighbors only in their own clique. Ignoring them, $d_e,s_e$ have neighbors only in $Z_e^+$. At $p,q$ the other neighbors consist of disjoint adjacent pairs $b_i,t_i$. For $b_i,t_i$ the private neighbors $v,a_i$ are nonadjacent to $p,q$. The vertices $a_i$ induce the triangle-free graph $H$. This also shows that the only four-cliques are the displayed ones and no five-clique occurs. Thus $B_i,C_i,L_e$ are exactly the units. Every exceptional owner has type 3.

The packing is maximum. Suppose another packing uses $w>0$ outside triangles. Their index edges form a matching of size $w$ because of the edges $v a_i$. For each of the $2w$ incident indices, using a triangle of $X_i^+$ forces the use of $b_i t_i$, since the opposite edge $v a_i$ is unavailable. A simultaneous triangle of $B_i$ then uses $pq$. This is possible for at most one such index. Hence among the displayed cliques at least $2w-1$ must supply no triangle. Each supplies at most one, as its triangles intersect in edges, and distinct displayed cliques have no common triangle. The total is at most $3N+2M+w-(2w-1)\le 3N+2M$. The same bound for $w=0$ is immediate.

At $v a_i b_i$ prescribe $a_i b_i$, opposite $vt_i$ in $C_i$. At $a_i a_j d_e$ prescribe $a_jd_e$, opposite $a_i s_e$ in $L_e$. There were no pair demands. Exactly one unprescribed mark per index remains, $v a_i$ opposite $b_i t_i$. The residual demands are exactly the outside triangles. Each has exactly two marks and the graph on these marks is $H$. This attains the two-mark lower bound.

In particular every odd cycle of length at least five occurs. On a cycle of length $2d+1$ each pair separately admits a perfect opposite coupling. The simultaneous transport optimum is $1/2$, and an integral cover using these marks costs $d+1$. Summing the pair inequalities gives the lower bound. Alternating around the cycle and adding the closing endpoint achieves it. Thus per-demand couplings cannot simply be combined, even for a graph realization with this prescribed maximum packing and these valid prescriptions. This does not obstruct Tuza's inequality or better prescriptions. For example, prescribing all the $v a_i$ instead hits every outside triangle immediately.

## Many pair demands without a common owner vertex

For a separate illustration take two stars of $2d$ edges sharing their central edge $AB$, with respective centers $A,B$ and distinct private leaves ($d\ge2$). Call the $r=4d-1$ edges $w$. For each edge take fresh $b_w,t_w$ and add two four-cliques on $w\cup\lbrace b_w,t_w\rbrace$ and $\lbrace b_w,t_w,p,q\rbrace$, using common fresh vertices $p,q$. On the $2d$ neighbors of each center in the original tree add a copy of $K_{d,d}$, with no other new edges.

Pack $w\cup\lbrace b_w\rbrace$ and $b_wt_wp$ at every index. The only outside triangles are the two families consisting of a center and an edge of its $K_{d,d}$. Indeed the leaf sets on opposite sides have no edges between them, each $K_{d,d}$ has no triangle and the extra clique vertices have the neighborhoods used in the preceding proof. The only units are the second four-cliques. As before $w'$ outside triangles use two distinct original tree edges each, so at least $2w'-1$ cliques are sacrificed when $w'>0$. This proves maximum cardinality $2r$. Each exceptional owner has only one marked edge, namely $w$. There are $2d^2$ two-owner demands and no three-owner demand. Their graph consists of two copies of $K_{d,d}$ with one vertex identified, before any unit purchases. This graph has unbounded excess of edges over vertices and the exceptional owners have no common vertex. Buying all $w$, all $b_wt_w$ and $pq$ gives an integral cover of size $2r+1$. These examples illustrate the sharing mechanism for a specified packing. They do not assert separation from all other sufficient conditions.
