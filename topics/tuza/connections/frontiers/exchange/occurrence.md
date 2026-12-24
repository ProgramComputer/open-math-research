# Counting repeated choices at any set of terminals

Extension of the [two-family argument](README.md), 24 December 2026. [Independent agent-assisted review](review/review.md) passed. No formal verification or priority claim.

The matching test for one terminal works with an **arbitrary nonempty set of terminals**, including adjacent terminals. More generally take any subgraph $H$ of a finite simple graph $G$ with $E(H)$ a strict subset of $E(G)$ such that no triangle of $G$ has exactly two edges of $H$. Write $F=E(G)\setminus E(H)$. Assume $H$ has an edge. Any induced subgraph satisfies the condition, including a subgraph obtained by deleting an arbitrary terminal set. There may be arbitrarily many triangles wholly in $F$.

Use the crossing triangles as a ground set $B$. Each $T\in B$ consists of exactly one old edge $\pi(T)\in E(H)$ and a pair $R(T)$ of new edges in $F$. For $X\subseteq B$, let $\pi X$ denote the set of its distinct old edges. Call $M\subseteq B$ a matching of pairs if its $R(T)$ are pairwise disjoint. This allows triangles on the same old edge. In the special case of an independent set meeting every triangle this is the colored auxiliary graph used by [Jandhyala, equation (3)](https://hexagonmath.org/pdf/2612.03499v1#page=8).

Use $k,s,a,b,t$ from the [main argument](README.md) with $s\ge0$ and $0\le t\le\lfloor s/2\rfloor$. Set

$$
p(X)=\max(0,|X|-|\pi X|+b(\pi X)-t),\qquad
c(X)=\max(0,|\pi X|-a(\pi X)-s+2t).
$$

These functions are nondecreasing and increase by at most one per new triangle. Let $\mathcal P$ be the inclusion-minimal **matchings of pairs** with positive $p$, and $\mathcal C$ the inclusion-minimal sets with positive $c$. A member of $\mathcal C$ has no repeated old edge.

**Claim.** Suppose $B=I\sqcup J$ is feasible for these families. Take a maximal matching of pairs $M$ in $I$, and let $S$ be the union of its $2|M|$ new edges. If Tuza's inequality holds on $F-S$, then it holds on $G$.

Take a maximum packing in $H-\pi M$ and append one triangle of $M$ per distinct old edge. This is a packing of size

$$
k-b(\pi M)+|\pi M|\ge k-t+|M|
$$

because $p(M)=0$. Combine it with a maximum packing in $F-S$. A cover of $H$ containing $\pi J$ costs at most $2(k-t)$ since $c(J)=0$. Buy $S$ as well. Every member of $I$ meets $S$ by maximality. Combining with a minimum cover of $F-S$ gives the desired budget.

**Consequence in a minimum failure.** No feasible partition exists, since $F-S$ is proper. For every such $H$ and every such $t$, take any inclusion-minimal infeasible subset $D$ of crossing triangles. Write $Y=\pi D$. The two-family lemma gives

$$
d_{\mathcal P}(D)+d_{\mathcal C}(D)\ge |D|+1.
$$

Each $T\in D$ lies in witnesses from both families whose intersection is exactly $\lbrace T\rbrace$. Since $p(D),c(D)>0$, subtraction gives

$$
d_{\mathcal P}(D)-p(D)+d_{\mathcal C}(D)-c(D)
\ge 1+b(Y)-t+2\nu(H-Y)-\tau(H-Y).
$$

Here $b(Y)$ need not exceed $t$, since repetitions consume some of the budget. If $t=0$ and $b(Y)>0$, the required combined excess is at least two. If $b(Y)=0$ it is at least one when $t=0$. When $H$ contains no triangles, $b(Y)=0$, $s=t=0$ and $c(X)=|\pi X|$. The test then detects the easy case of distinct colors. This is a limitation of the test.

**A sharpened cover count.** Let $\mathcal A$ be the family of minimal forbidden sets for the ordinary old-edge cost $\max(0,|Z|-a(Z)-s+2t)$ on $Y$. Every member of $\mathcal C$ contained in $D$ chooses one representative per edge of some member of $\mathcal A$. Hence

$$
d_{\mathcal C}(D)\le d_{\mathcal A}(Y)+|D|-|Y|.
$$

Steps adding a previously unseen old edge give a legal projected sequence. Every remaining step uses a fresh occurrence of an already seen old edge, and there are at most $|D|-|Y|$ such occurrences. The inequality is sharp if every edge of $Y$ belongs to a forbidden set in $Y$. Indeed a longest projected sequence sees every old edge, and one can then add each extra occurrence by replacing the representative of its edge in any corresponding forbidden set. This condition holds on our minimal infeasible $D$ by the witnesses above. Thus $d_{\mathcal P}(D)+d_{\mathcal A}(Y)\ge|Y|+1$.

Run the [finite checks](check.py) as described in the main note. The occurrence test uses all labeled graphs and all proper nonempty vertex deletions on five vertices, retaining old graphs with an edge and at least one crossing triangle.
