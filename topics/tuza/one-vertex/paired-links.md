# Simultaneous reductions at the endpoints of one edge

Structural result on [Tuza's triangle packing and covering conjecture](https://github.com/ProgramComputer/open-math-research/issues/343), 26 December 2026. No claim of formal verification or priority.

## 1. A comparison of exact reductions

We use [Ruilin Shi's joint assertion and first failure, Section 2](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L135-L212). In a finite simple graph $G$, denote by $\nu(G)$ the largest number of edge-disjoint triangles and by $\tau(G)$ the least number of edges meeting every triangle. A graph is classified if all triangle components are four-cliques or five-cliques. Here two triangles are adjacent if they share an edge, and a component consists of the edges of a connected set of triangles maximal for this adjacency. The joint assertion is $\tau\le2\nu$, with equality only in a classified graph.

Throughout, $G$ is a first failure of the joint assertion. It has no isolated vertices, fails the assertion, and satisfies it on every subgraph with fewer edges. Shi's Lemma 2.1 gives $\tau(G)=2\nu(G)$ and every edge is on at least two triangles.

For comparison, [Shi’s two-center and three-center reductions](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L1500-L1540) in [the four-clique-free setting](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L1973-L2005) use the independent common neighborhoods of adjacent vertices. Here the two centers may share a whole cycle of edges in their links. A standard packing and cover reduction can reach the exact bound $2\nu(G)$, with no strict saving. Our approach compares two exact reductions. An edge paid separately in one reduction is left in the other remainder. Classification there can show the payment was unnecessary.

Call a remainder $R=G-D$ **exact** for a given set $C$ of cover payments if $D$ is nonempty, $D$ contains the edges of $p$ pairwise edge-disjoint triangles, and $C$ has at most $2p$ edges and meets every triangle lost in passing from $G$ to $R$. Then

$$
2\nu(G)\le\tau(R)+|C|\le2\nu(R)+2p\le2\nu(G).
$$

In particular $R$ is classified. No payment in $C$ can be omitted.

**Lemma 1.** Suppose two remainders $R_1,R_2$ are exact for payments $C_1,C_2$ and there is an edge $e$ of $R_1$ absent from $R_2$. Suppose the endpoints of the edges in the symmetric difference of $E(R_1)$ and $E(R_2)$ induce a triangle-free subgraph of $G$. If $e$ is paid in $C_2$, some triangle of $G$ containing $e$ has a second edge absent from both remainders and no other payment in $C_2$.

**Proof.** The edge $e$ lies in no triangle of $R_1$. Otherwise it lies in a four-clique there by classification. Every other edge of that clique remains in $R_2$. Indeed a second missing edge would put at least three vertices of this clique among the endpoints in the hypothesis. The two remaining faces sharing the opposite edge belong to one triangle component of $R_2$. Classification forces $e$ to remain, a contradiction.

Thus no triangle in $R_2+e$ contains $e$ either. It would have to use another edge of the symmetric difference. Since $C_2$ cannot omit $e$, there is a triangle whose only payment is $e$. We have just seen that such a triangle has a second edge absent from $R_2$, and this edge is also absent from $R_1$ by the hypothesis. $\square$

## 2. Two matchings on a common neighborhood

Take adjacent vertices $x,z$ in $G$. Write $L_x$ for the link at $x$ after removing $z$, namely the induced graph on $N_G(x)\setminus\lbrace z\rbrace$, and define $L_z$ symmetrically. Their common vertex set is $T=N_G(x)\cap N_G(z)$.

Take edge-disjoint matchings $M$ of $L_x$ and $N$ of $L_z$. These can share vertices. Put $P=M\cup N$ and $s=|P|$. A set $A_x$ of vertices in $L_x$ pays the edges from $x$ to those vertices. Define $A_z$ similarly. We require $A_x,A_z$ to be vertex covers of the respective links for now. Let $\epsilon=0$ if $T\subseteq A_x\cup A_z$, and $\epsilon=1$ otherwise. In the latter case also pay $xz$. These payments meet every triangle through $x$ or $z$. Their number is

$$
c=|A_x|+|A_z|+\epsilon.
$$

**Theorem 2.** Neither of the following configurations occurs in $G$.

1. $c\le s$ and a common vertex $u$ is matched by both matchings.
2. $c\le s+1$ and $P$ contains an alternating cycle whose vertex set induces a triangle-free graph. Some vertex $v$ of this cycle has a neighbor $y$ in $L_z$ missed by $N$.

In particular the second obstruction permits one extra covering edge beyond the direct comparison of costs. We use the edge $xz$ in a packing to compensate, then change the direction of the alternating cycle.

**Proof of part 1.** Delete $x,z$ and $P$. This gives an exact remainder by packing $M$ at $x$ and $N$ at $z$, and by paying $P$ and the $c$ edges just described. In the second reduction keep the two edges of $P$ incident with $u$, replacing the corresponding two packed triangles by $xzu$. The new packing has size $s-1$ and the payments number at most $(s-2)+s=2(s-1)$. The second remainder is also exact.

The larger remainder is classified and differs from the smaller by just two incident edges. Its maximum packing can avoid both. Indeed in a four-clique use the face opposite their common endpoint, and in a five-clique take the two triangles complementary to a four-cycle containing the two edges. Edges in different components can be avoided separately. Thus the two remainders have equal packing number, whereas exactness makes their packing numbers $\nu(G)-s+1$ and $\nu(G)-s$. This proves part 1. $\square$

**Proof of part 2.** On the alternating cycle either assignment of its two matchings to $x,z$ is allowed since all its vertices lie in $T$. The vertex $y$ is off the cycle, so it remains unmatched by $N$ after the swap. In the first assignment write $vu\in N$, $up\in M$. Delete $x,z$ and the edge set

$$
(P\setminus\lbrace vu,up\rbrace)\cup\lbrace yv\rbrace.
$$

Pack as before at $x,z$ except for the two triangles on $vu,up$. Instead append $xzu$ and $zyv$. The edge $zu$ was freed at $vu$, as was $zv$. The edge $xu$ was freed at $up$, and $zy$ was unused. Thus the new packing still has size $s$. The payments consist of the displayed $s-1$ edges and the $c$ edges through $x,z$, so this is an exact remainder.

Swap the cycle assignment and repeat. The two retained edges now go two steps from $v$ in the other direction. The two pairs are disjoint as sets of edges, including on a four-cycle. Their endpoints induce a triangle-free graph by hypothesis. Apply Lemma 1 to any edge of the first pair. The common absences other than edges at $x,z$ are paid in the second reduction. Every triangle through $x$ or $z$ already has a payment there. This is again impossible. $\square$

**Local version.** Both parts still hold if $A_x$ need cover only the edges of $L_x$ incident with an endpoint of $M$, and $A_z$ need cover only the edges of $L_z$ incident with an endpoint of $N$ or, in part 2, with $y$. In both cases the link covers may also omit the edges of $P$ paid separately in both reductions, and in part 2 they may omit $yv$. To see this, replace the deletion of $x,z$ by deletion of $xz$, the spokes from $x$ to the endpoints of $M$, and the spokes from $z$ to the endpoints of $N$ and to $y$ in part 2. These are the same deletions in both reductions. All packed edges at the centers are still deleted. The smaller cover conditions suffice for triangles lost via those spokes, and every triangle at a center on a retained pair still has a payment there. The comparison is unchanged.

## 3. A consequence for common neighborhoods

**Corollary 3.** Suppose $N_G(x)\setminus\lbrace z\rbrace=T$ and the graph $G[T]$ is bipartite. Put $Y=N_G(z)\setminus(T\cup\lbrace x\rbrace)$. Choose any matching $B$ in $G[Y]$ and any vertex cover $W$ of $G[Y]$. Choose a side $A$ of a bipartition of $G[T]$ such that every neighbor in $Y$ of a vertex of $A$ lies in $W$. Then

$$
|W|\ge |B|+1.
$$

If equality holds, every vertex in $Y$ with a neighbor in $T$ is covered by $B$. In particular $|Y|\ge2$.

**Proof.** The set $T$ is nonempty since $xz$ belongs to two triangles. We claim it has two edge-disjoint perfect matchings. Let $M$ be a maximum matching. If a vertex $t$ is missed, add $zt$ to get a matching in the full link of $x$. A minimum vertex cover of $G[T]$ together with $z$ has the size of this new matching by König's theorem, contradicting [Shi's matching endpoint condition, Lemma 2.3](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Sparse.tex#L247-L269). If deleting $M$ lowers the matching number, a minimum vertex cover of $G[T]-M$ together with $z$ has size at most $|M|$ and covers the full link minus $M$, another contradiction. Thus $M$ and a disjoint perfect matching $M'$ exist.

Take $N=M'\cup B$, $A_x=A$ and $A_z=(T\setminus A)\cup W$. These are link covers, and together they pay every common vertex. Hence $c-s=|W|-|B|$. The two perfect matchings form a union of alternating cycles and their vertices induce a bipartite graph. Theorem 2 gives both conclusions.

For $Y$ empty take $W=B=\varnothing$. For $Y$ a singleton, take $W=Y$ and $B=\varnothing$. Its single vertex has a neighbor in $T$, since its edge to $z$ lies in a triangle. Each case is excluded. $\square$

Thus two adjacent vertices with bipartite common neighborhood in a first failure cannot have identical closed neighborhoods, or have one closed neighborhood obtained from the other by adding just one vertex. The corollary also applies to arbitrarily large differences in the neighborhoods when the matching and cover conditions hold. Nonbipartite common neighborhoods and larger differences in general remain outside this consequence.
