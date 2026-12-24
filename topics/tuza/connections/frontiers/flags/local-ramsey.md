# Local Ramsey savings with overlapping vertex sets

**Consequence, 24 December 2026.** This combines the [Ramsey test](ramsey.md) and the random assignment in the [density proof](density.md#overlapping-subgraphs). There is no Lean or Rocq verification.

For any finite loopless multigraph write $D=2\nu^{\ast}(G)-\tau(G)$ and $t_i=\tau(G[U_i])$ for a finite family of vertex sets. Write $A(c)=a(\lceil c/2\rceil)$, where $a$ is the minimum independence number among triangle-free graphs of the indicated order. For pairwise disjoint sets,

$$
4D\ge\sum_i A(t_i).
$$

For overlapping sets and nonnegative weights with $\sum_{i:v\in U_i}\lambda_i\le1$ for every vertex,

$$
16D\ge\sum_i\lambda_i A(t_i).
$$

Use the ranked sets $B,R$, the threshold $0<z<1/4$, and the sets $L,H,M$ of the density proof. In particular $p=|R\setminus L|$, $H=\lbrace e:f(e)>1-2z\rbrace$ and $M=E(G)\setminus(L\cup H)$. Write $c_i=|M[U_i]|$ and $h_i=|H[U_i]|$. Since $L$ is triangle-free, $c_i+h_i\ge t_i$.

For disjoint sets, start with the $\tau(G)+p$ purchases $H\cup M$. In each $U_i$ take a cut crossing at least $\lceil c_i/2\rceil$ of its $M$ edges. On these crossing copies join two when they form a triangle with one copy of $L$. The same argument as in the Ramsey test makes this conflict graph triangle-free. Restore a largest independent set, saving at least $A(c_i)$. No triangle can survive. Two restored edges sharing a vertex must come from the same $U_i$, and a triangle with at most one restored edge is excluded by its weight sum. Hence $p\ge\sum_i A(c_i)$. Adding isolated vertices shows $A(t_i)\le A(c_i)+h_i$, so $\sum_i A(t_i)\le p+|H|$. The integral of this last upper bound over $z$ is at most $D$ by the ranked budget. A tail copy contributes $\min(f,1/4)+\max(2f-1,0)/4\le f$, and a top copy contributes $\max(2f-1,0)/4$.

For overlapping sets use the random disjoint subsets $V_i\subseteq U_i$ in the density proof. Write $b_i=|M[V_i]|$, so $\mathbb E b_i\ge\lambda_i c_i/2$. For $1\le b\le c$, disjoint unions give $A(c)\le\lceil c/b\rceil A(b)$. Indeed $\lceil c/b\rceil$ copies of a triangle-free graph attaining $a(\lceil b/2\rceil)$ have at least $\lceil c/2\rceil$ vertices. Restrict to that many vertices. Thus $A(b)\ge bA(c)/(2c)$ for $0\le b\le c$ with $c>0$. The disjoint bound on purchases gives

$$
p\ge\sum_i\mathbb E A(b_i)\ge\frac14\sum_i\lambda_i A(c_i).
$$

Terms with $c_i=0$ contribute zero. Since $\sum_i\lambda_i h_i\le|H|$, integration proves the second claim.

For simple graphs, either sum may replace $A(t_i)$ by the larger of $A(t_i)$ and $t_i^2/(2|U_i|^2)$ on each nonempty set independently. Indeed, partition the indices according to which term is larger, making this choice *before* the random assignment. In the disjoint purchase estimate each block can use its own better construction. The bound for the expectation of that fixed construction on $V_i$ is at least one quarter of its weight times the bound on $U_i$, by the corresponding argument in either proof. The same exception charge of $h_i$ suffices for both estimates.
