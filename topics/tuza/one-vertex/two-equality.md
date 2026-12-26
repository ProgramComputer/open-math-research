# Equality with two bipartite links on each base triangle

Proposed partial theorem for [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026. No formal verification or priority claim.

## 1. Statement and proof outline

Write $\nu(G)$ for the maximum number of edge-disjoint triangles and $\tau(G)$ for the minimum number of edges meeting all triangles in a finite simple graph $G$. A vertex link is the graph induced by the neighbors of the vertex. A triangle component is a maximal family of triangles connected through shared edges, identified with the union of their edges. Say that a graph is classified if every triangle component is a four-clique.

**Theorem 1.** Suppose $G$ has a vertex $z$ such that each triangle of $H=G-z$ contains at least two vertices whose links in $H$ are bipartite. Then $\tau(G)\le 2\nu(G)$. Equality holds precisely when $G$ is classified.

**Corollary 2.** If deleting one vertex and either one edge or the three edges of one triangle leaves a graph in which each triangle has at least two vertices with bipartite links, then $\tau(G)\le 2\nu(G)$.

The inequality of Theorem 1 follows from [the marking theorem](marking.md). The extra work is to classify equality, so as to gain the payment for an additional deletion. This extends [the corresponding result for all links bipartite](equality.md), hereafter called the **one-vertex equality proof**. That proof gives the motivation from Ruilin Shi's [approach to the joint inequality and equality problem](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L52-L115). We use the triangle reduction in its Lemma 3, following [Shi, Lemma 2.1](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L170-L212).

The proof has three stages.

1. We show that in a smallest failure of the equality assertion every vertex sees $z$. The [missing-spoke proof](missing.md) handles the case of a missing edge from $z$ to a vertex with nonbipartite link.
2. In a cone we compare two sizes of a matching in the link of a distinguished vertex. We show that restoration of the distinguished edge increases this size even when the packing condition on the comparison involves the spoke at the **other** endpoint.
3. We combine two comparisons with disjoint sets of exposable common neighbors. The packing tests at the two centers force a classified graph $C-uz$. Restoring the spoke $uz$ gives an unclassified cone $C$ with a single isolated base edge $uw$ alongside the disjoint triangles. This contradicts the comparison at the second center.

## 2. The comparison in a cone

Call vertices of $H$ with bipartite link active. Preserve this designation when passing to subgraphs, even if further links become bipartite. Every base triangle, meaning a triangle avoiding $z$, has at least two active vertices, so the base contains no four-clique. In particular every four-clique of $G$ contains $z$. We call $xz$ the spoke at $x$, and a graph retaining all spokes a cone. In a classified cone the base consists of disjoint triangles and isolated vertices, since every base edge forms a triangle with $z$.

Assume a smallest failure $G$ of the equality assertion as in [Proposition 1 of the missing-spoke proof](missing.md). It is a cone with minimum degree at least four. For every active $x$, Lemma 4 of the one-vertex equality proof gives the following conclusions.

* The link at $x$ in $H$ has a perfect matching and minimum degree at least two.
* For a maximum matching $M$ of that link the graph $B=G-x-M$ has $\nu(B)=\nu(G)-|M|$ and $\tau(B)=2\nu(B)-1$. Call the latter relation near-tightness.

That lemma needs only the bipartiteness of the link at $x$, the absence of base four-cliques, and the assertions on proper subgraphs and minimum degree already established. Its preliminary treatment of an absent spoke is unnecessary here.

As in Lemma 5 there is a proper subcone $R$ missing a base edge $yt$, with $y$ active and $F=R+yt$ still a proper subgraph of $G$, such that both endpoints have base neighbors in $R$, $F$ is unclassified and, for $k=\nu(R)$,

$$
\tau(R)=2k-1,\qquad \tau(F)=2k,\qquad \nu(F-yz)\le k. \tag{1}
$$

Indeed take $R=B$ above, choosing an active $x$ and an edge $yt$ of $M$ with active endpoint $y$. Such an $x$ exists since each base edge lies in a base triangle and the minimum degree is at least four. Each of $y,t$ starts with at least three base neighbors and loses just $x$ and the other endpoint. Moreover $y$ starts with at least four base neighbors since its bipartite link has minimum degree at least two. Thus $y$ still has at least three base neighbors in $F$, ruling out classification. The payments and packing switch in Lemma 5 prove (1) without any assumption on the link at $t$.

Minimize the number of vertices among these comparisons, retaining all requirements including the active initial endpoint, the nonisolated endpoints in the base of $R$ and the unclassified restoration. For such a comparison let $T_y$ be the base link of $y$ in $R$, and $T_y^+$ its link in $F$, again without $z$. Write $r$ for the matching number of $T_y$ and $L$ for the common base neighbors of $y,t$ in $R$. The new vertex $t$ of $T_y^+$ has neighborhood $L$.

**Lemma 3.** The matching number of $T_y^+$ is $r+1$. This conclusion applies also to any comparison on at most $|V(R)|$ vertices satisfying the same conditions except that $\nu(F-tz)\le k$ may replace $\nu(F-yz)\le k$ in (1). The vertex $y$ must still be active.

**Proof.** For either choice of the last inequality run the proof of Lemma 7 of the [one-vertex equality proof](equality.md). We give the dependency check and the two packing changes required for the second choice.

Suppose the matching number stays $r$. For any maximum matching $M$ of $T_y$, put $B=R-y-M$ and $h=k-r$, using the notation of that proof for the comparison under examination. The bounds $\nu(B)\le h$ and $\tau(B)\ge2h-1$ use only $\nu(R)$ and $\tau(F)$. If $B$ is near-tight, (2) and (3) there use these same bounds. In particular for every matching edge $uv$ we obtain

$$
\tau(B+uv)=2h,\qquad \nu(B+uv-uz)\le h
$$

and also the other spoke inequality by reversing $u,v$. At least one of $u,v$ is active since $yuv$ is a base triangle. Thus if both are nonisolated in the base of $B$, orienting this smaller comparison at an active endpoint forces $B+uv$ classified by minimality of the original comparison.

Section 4.1 of the one-vertex equality proof now excludes an unmatched base neighbor. It uses only packings into $R$, covers of $F$ and the facts just recalled. With $M$ perfect, the remaining arguments of Sections 4.2 and 4.3 there use the spoke inequality of (1) only in the following two switches.

* In Section 4.2, $B$ is classified, $w\in L$ and $wu\in M$. If we have the bound on $F-tz$, replace $ywu$ by $ywt$ and append $yuz$. These use no $tz$. A maximum packing of $B$ can avoid $wt,tz,uz$ by taking the face opposite $t$ in the clique of $wt$ and avoiding $uz$ separately. Indeed $u$ is outside that clique since $wu$ is absent. With the other matching triangles this gives $k+1$.
* In the final paragraph of Section 4.3, $M=\lbrace uv\rbrace$, $u$ is isolated in the base of $B$ and $tv$ is present. In the original proof Lemma 6 supplies a maximum packing avoiding $vz,vt$. For the bound on $F-tz$ we need instead to avoid $tz,vt$. In fact no minimum cover of $B$ can contain $tz$. Otherwise add $yv,uz$ to such a cover. These two edges cover the four-clique on $y,u,v,z$, and $tz,yv$ cover $ytz,ytv$. These are all the additional triangles of $F$, since $u$ is isolated in the base of $B$ and $y$ has only $u,v,t$ as base neighbors in $F$. The cost is $2h-1+2<2k$. Thus Lemma 6 applied at $t$ supplies the desired packing. It automatically misses $uz$, so append $yvt,yuz$ to obtain $k+1$.

In both cases this contradicts the bound on $F-tz$. The other packing choice, using the bound on $F-yz$, is exactly that of the one-vertex equality proof. No other step of its Lemma 7 needs a link at an inactive vertex or a particular choice of spoke in the comparison. $\square$

## 3. The first set of exposable neighbors

Return to the original minimal comparison. Let $W_y\subseteq L$ consist of those common neighbors some maximum matching of $T_y$ can leave unmatched. It is nonempty by Lemma 3. Fix $w\in W_y$ and a maximum matching $M$ missing $w$. Set

$$
A=R-y-M-wt,\qquad D=A+wt,\qquad h=k-r-1.
$$

**Lemma 4.** The graph $A$ is a near-tight cone of packing number $h$, $D$ is unclassified and

$$
\tau(D)=2h,\qquad \nu(D-wz)\le h.
$$

Moreover $t$ has a base neighbor in $A$. If $w$ has one too, then $w$ is inactive and $t$ is active.

**Proof.** Section 5 through Lemma 8 in the one-vertex equality proof applies verbatim. It uses only the bipartite link at $y$, the original spoke inequality of (1), and the classification of smaller equality graphs. It gives the conclusions for $A$ and the nonclassification of $D$. As at the start of Lemma 9 there, any cover of $D$ extends to $F-yz$ by paying $M$ and the $r+1$ edges to a minimum vertex cover of $T_y^+$. Thus $\tau(D)\ge2k-1-(2r+1)=2h$. Restoring $wt$ to $A$ gives the reverse inequality. A packing in $D-wz$ extends by the $r$ matching triangles and $ywz$ into $R$. This proves the packing assertion.

If $t$ were isolated in the base of $A$, then $w$ would be its only base neighbor in $R$. Extend a minimum cover of $A$ by $M$, a minimum vertex cover of $T_y$ paid at $y$, and $yz,wt$. This covers $F$ with $2h-1+2r+2<2k$ payments. Finally if $w$ also has a base neighbor in $A$ and is active, then the comparison at $wt$ contradicts minimality. So in this case $w$ is inactive and $t$ is active by the triangle $ywt$. $\square$

There must exist $w\in W_y$ having a base neighbor in $A$. Otherwise every member of $W_y$ has exactly $y,t$ as its base neighbors in $R$, since its witnessing matching misses it. Two such members would give the strict reduction of the last paragraph after Lemma 9 of the one-vertex equality proof. More explicitly, pack $yw_1z,tw_2z$, pay $yz,tz$ and delete $w_1,w_2$ and these two paid edges. This gives $\tau(R)\le2k-2$. A single member $w$ is also impossible. Take a minimum vertex cover of $T_y$ containing $L\setminus\lbrace w\rbrace$ by the alternating path argument of [the marking proof, Lemma 6](marking.md). Pay this cover at $y$, $M$ and $yz,wt$ beyond a minimum cover of $A$. This covers even $F$ at cost $2k-1$.

Consequently $t$ is active. In fact **every** member of $W_y$ has a base neighbor in its corresponding $A$. To see this, take a member $w$ with a base neighbor in $A$ and suppose another member $w_0$ has only $y,t$ as base neighbors in $R$. Then $w_0$ has only $t$ as a base neighbor in $D$, since $w_0t$ is outside $T_y$. In $D-tz$ neither $tw_0$ nor $w_0z$ lies on any triangle. If $\nu(D-tz)>h$, a packing of that size would therefore extend by $tw_0z$ to a packing of size at least $h+2$ in $D$. But $\nu(D)\le\nu(A)+1=h+1$. We get $\nu(D-tz)\le h$, giving a smaller comparison at the active endpoint $t$ of $tw$, contrary to minimality.

Define $T_t,T_t^+$ and $W_t$ by interchanging $t,y$, and let $s$ denote the matching number of $T_t$. No edge belongs to both $T_t,T_y$ since such an edge with $y,t$ would give a base four-clique. Thus $T_t$ is exactly the base link at $t$ in $D$, while its deletion of $w$ is that link in $A$.

**Lemma 5.** The sets $W_y,W_t$ are disjoint.

**Proof.** For each $w\in W_y$, apply Lemma 3 at $t$ in $A$ with restoration $tw$. Its hypotheses hold by Lemma 4 and the preceding argument. Here the packing bound is on $D-wz$, which explains the need for the alternative spoke in Lemma 3. Adding $w$ to $T_t-w$ increases the matching number, so every maximum matching of $T_t$ covers $w$. $\square$

## 4. The two packings at disjoint sets of exposable neighbors

Fix $w,M,A,D,h$ as in Lemma 4. By Lemma 5 every maximum matching in $T_t$ uses an edge at $w$. Write such a matching as $N\cup\lbrace uw\rbrace$, so $|N|=s-1$ and $N$ is maximum in $T_t-w$. Put

$$
C=R-\lbrace y,t\rbrace-M-N=D-t-N,\qquad p=r+s+1,\qquad q=k-p=h-s.
$$

Here $uw$ remains an edge of $C$ since $M$ misses $w$ and $N$ misses both $u,w$.

**Lemma 6.** We have

$$
\nu(C-wz-uw)\le q,\qquad \nu(C-uz)\le q,\qquad \tau(C)\ge2q+1.
$$

**Proof.** As in [Lemma 7 of the marking proof](marking.md), append the triangles given by $M$ at $y$ and $N$ at $t$ in both packing tests. For the first, also append $ywz,twu$ in $R$. For the second, append $ytw,tuz$ in $F-yz$. Each extension uses $p$ triangles. The two matchings have disjoint edge sets, and $y,t$ are not adjacent in $R$, so the indicated triangles are pairwise edge-disjoint and require only the deleted edges from $C$.

In both links $T_y,T_t$ choose a bipartition placing all of $L$ on the first side by restricting a bipartition of the corresponding augmented link. Every member $v$ of $W_y$ other than $w$ must be matched by every maximum matching of $T_t-w$. Otherwise a matching of size $s-1$ in $T_t$ misses both $v,w$. An augmenting path would leave at least one still unmatched since its endpoints lie on different sides. This contradicts Lemma 5.

By the same alternating path argument as above, choose minimum vertex covers $K_y,K_t$ of $T_y,T_t-w$ respectively, the first containing $L\setminus W_y$ and the second containing $W_y\setminus\lbrace w\rbrace$. Extend a cover of $C$ to $F$ by paying $M,N$, these two vertex covers at $y,t$, and $yz,tz,tw$. The edge $tw$ handles the omission of $w$ from the second link and pays for $ytw$. Every other restored base triangle $ytv$ meets a payment to one of the two vertex covers. The cost beyond $C$ is

$$
2(r+s-1)+3=2p-1.
$$

The cover number of $F$ is $2k$, so the desired lower bound follows. $\square$

We now extract the classification. The second packing test and the cover bound give

$$
2q\le \tau(C-uz)\le 2\nu(C-uz)\le 2q.
$$

Thus $C-uz$ is classified. The vertex $u$ is in no triangle there since every four-clique contains $z$. Take the $q$ base triangles of its four-cliques. Any neighbor $a\ne w$ of $u$ in the base of $C$ allows appending $uaz$ in $C-wz-uw$, contradicting the first packing test. So $w$ is the only base neighbor of $u$. It cannot belong to a four-clique of $C-uz$, since a minimum cover there could then pay $wz$ and cover even $C$, contrary to $\tau(C)\ge2q+1$. We conclude that the base of $C$ is a disjoint union of $q$ triangles, the isolated edge $uw$ and isolated vertices.

The edge $uw$ is also isolated from all other base edges in $D-t$ since $N$ misses both $u,w$. Take minimum covers of the $q$ four-cliques paying all edges of $T_t-w$ outside $N$. This is possible because all those edges lie in the cliques and each base triangle has at most two vertices of $T_t$ by bipartiteness. Add $N,tz,uw$. This covers $D$. Indeed $w$ has only $u,t$ as base neighbors there. The cost is $2q+s+1$. By Lemma 4 we need $2h=2q+2s$, so $s=1$.

Now $N$ is empty and $t$ has no further base neighbor $a$ besides $w,u$ in $D$. Otherwise take the $q$ base triangles above, then $taz,uwz$ in $A=D-wt$, giving $q+2>h$ triangles. Thus $D$ is classified, with the new base triangle $tuw$ and the $q$ old ones. This contradicts Lemma 4, proving Theorem 1. $\square$

**Proof of Corollary 2.** Apply Theorem 1 after deleting the specified edge or the three edges of the specified triangle, keeping $z$. In an unclassified graph the saving of one permits restoring a single edge by paying it, or restoring a triangle by appending it to a packing and paying all three edges. In a classified graph the argument of Section 6 of the one-vertex equality proof applies without change. Its only use of the base hypothesis is through the classification into four-cliques. $\square$

This does not settle the conjecture for arbitrary graphs. Even one base triangle with fewer than two active vertices can interrupt the induction at a matching edge with neither endpoint active.
