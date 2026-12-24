# How many opposite spokes must be packed?

Extension to the [pair argument](proof.md). [Independent agent-assisted review](review/README.md) passed, no formal verification. Use the notation and the numbered local observations there. A chosen edge here means any edge of a chosen owner. Call it marked when its opposite spoke is packed in a unit. An owner has $q\in\lbrace 1,2,3\rbrace$ marks. Let $n_i$ be the number with $q=i$, so $r=n_1+n_2+n_3$.

**Localization.** Every three-owner demand contains at least two marked edges.

Consequently the pair prescriptions leave a cover problem only on the $n_2+2n_3$ unprescribed marks. In the [pair bound](proof.md) one may take

$$
b\le n_2+2n_3.
$$

In particular Tuza's inequality holds if $n_1\ge 2m+n_2+3n_3-1$. This test allows arbitrary interactions and no restriction on the number of three-owner demands.

## Proof of localization

Write a three-owner demand as $v_0v_1v_2$. Owner $X_i$ has vertices $v_j,v_k,x_i$ where $\lbrace i,j,k\rbrace=\lbrace 0,1,2\rbrace$ and tip $t_i$. The six vertices $v_i,x_i$ are distinct by edge-disjointness. All tips are outside these six. Indeed any other owner shares one vertex with $X_i$ and the edge from that vertex to $t_i$ is in $R$. The opposite or private spokes are $x_i t_i$.

For each $i$ we seek to replace $X_i$ with a page $x_i t_i v_j$ where $j\ne i$, and then insert the demand. Initially choose a cyclic permutation $i\mapsto j$. The three pages and the demand are disjoint. We must free the three private spokes and the three terminal spokes $t_i v_j$ in $R$.

Units through distinct terminals $v_j$ are separated by observation 1, as every pair of terminals lies on an owner. No unit through a terminal contains any private spoke. The only possibility would be a unit containing $v_i,x_i,t_i$. Then $v_i t_i$ forces equality of all tips by uniqueness on both pairs $v_i,v_j$ and $v_i,v_k$. But $v_i x_i$ is a connector between $X_i$ and $X_j$ at $v_k$, contrary to the same-tip exclusion in the first exchange. Thus if all private spokes are unused, the three terminal spokes can simply be freed independently, augmenting the packing.

Suppose only $x_0t_0$ is packed, in a unit $B$. No unit through $v_1$ or $v_2$ shares an edge with $B$, by observation 1 at $X_0$. We consider $B$ and the units through $v_0$.

No unit contains two private spokes. If $B$ contained another private spoke $x_i t_i$, then $t_i=t_0$ by uniqueness on the pair consisting of $x_i$ and the common vertex of $X_i,X_0$. But $x_i x_0$ in $R$ would then be a connector forbidden by the same-tip exclusion.

For a cyclic choice with assignment $v_0 t_i$, the only way the two unit changes can interfere is when $v_0t_i$ is packed in a second four-clique, $B$ is also a four-clique, and their shared edge is opposite each required edge. In every other case observation 3 permits one of the two changes to avoid the common edge as well. If $t_1\ne t_2$, this obstruction cannot occur in both orientations. Both four-cliques would contain $v_0$ and the endpoints of the same edge opposite $x_0t_0$ in $B$, hence they would coincide. Their opposite edges $v_0t_1$ and $v_0t_2$ would then be equal. If $t_1=t_2=t_0$, the two required edges have common endpoint $t_0$, so the obstruction is again impossible.

If $t_1=t_2\ne t_0$, use a different assignment. Take $v_1t_0,v_2t_1,v_1t_2$ as terminal spokes. They are distinct, require at most two assignments at each terminal and meet no unit through $v_0$ in a required way. Observation 3 suffices at $v_1$, and all three groups of changes (including $B$) are separated. This gives the forbidden packing improvement in every case with only one mark.

## The complementary estimate for many packed spokes

Suppose instead that after the $m$ other exceptional owners are paid in full, **there is no pair demand among the chosen owners**. The following estimate needs no limit on the three-owner demands.

$$
\tau(G)\le 2k+m+\left\lfloor (n_1-n_3)/8\right\rfloor .
$$

Choose an independent fair bit for every graph vertex. Buy each edge of each chosen owner with equal bits at its ends. These payments settle all three-owner triangles because every triangle has two equal bits. At a monochromatic owner buy all three edges, which by themselves meet every page. At a split owner purchase the unique same-bit edge and its opposite spoke. If that spoke is packed, request it in its owning unit as in the [pair proof](proof.md). If unused, buy it separately.

Before sharing, an owner costs $3$ with probability $1/4$ and $2$ otherwise. For each marked edge, the chance that it is the unique same-bit edge is $1/4$. Conditional on any realized coloring, the unit rule saves at least half the total number of requests at no cost to the other owners. The expected cost is therefore at most

$$
2(k-r-m)+3m+9r/4-(n_1+2n_2+3n_3)/8
=2k+m+(n_1-n_3)/8.
$$

Some integral cover attains at most the floor. The proof couples the terminal choices by a common vertex coloring and conditions the unit payments on the actual requests. The terminal choices need not be independent. No fractional solution is rounded without checking feasibility.

## Simultaneous use

Fix pair prescriptions from the first proof, retaining only the ones used for a pair demand at their tails or at the first step. Let $F$ be the owners with these fixed prescriptions and $U$ all remaining chosen owners. Buy the fixed edge and request its opposite at every $X\in F$. At those owners also buy the other two edges whenever they have equal endpoint bits. Use the split/monochromatic rule at $U$. The fixed prescriptions meet every pair, all equal-bit edges are bought, and the joint unit rule still saves at least half the number of requests. This gives

$$
\tau(G)\le 2k+m+\left\lfloor |F|/2 + (n_1(U)-n_3(U))/8\right\rfloor .
$$

Each owner of $F$ costs at most three on average before the savings, since each extra edge is bought with probability $1/2$. This bound can be loose. In particular neither it nor the localization theorem settles the case of arbitrary type 3 owners.
