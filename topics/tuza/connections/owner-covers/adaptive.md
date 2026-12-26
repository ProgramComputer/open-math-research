# Matching the triangles missed by a cut

26 December 2026 UTC. Proposed partial theorem for [Tuza's conjecture](https://doi.org/10.1007/BF01787705) and [issue 343](https://github.com/ProgramComputer/open-math-research/issues/343). No Lean or Rocq verification or priority claim.

## 1. Statement

Let $G$ be a finite simple graph and $B$ a subset of its edges. Call members of $B$ blue and the other edges red. Suppose every triangle has at least two blue edges. A **contact** is a triangle with exactly two blue edges. Form the graph $K$ whose vertices are the contacts and whose edges join contacts sharing an edge of $G$. An independent set of $K$ is precisely an edge-disjoint packing of contacts. Write $\alpha(K)$ for its maximum size.

**Theorem 1.** If $K$ is triangle-free then the minimum size of an edge set meeting every triangle satisfies

$$
\tau(G)\le \frac{|B|+\alpha(K)}{2}.
$$

If at least one contact occurs, the inequality is strict.

There is no bound on the number of all-blue triangles containing a given edge. The triangle-free hypothesis concerns $K$, which may have long odd cycles. It implies that every edge of $G$ belongs to at most two contacts, so $K$ has maximum degree at most three. An adjacency of $K$ is called red or blue according to the edge shared in $G$. A degree-three vertex has one red and two blue adjacencies.

**Corollary 2.** For any maximum packing $P$ of $k$ edge-disjoint triangles choose $b>0$ members with no private page. That is, no triangle meets the edge set of $P$ in just one edge belonging to a chosen member. Delete the edges of the other $m=k-b$ members. Color the $3b$ chosen edges blue and form the contact graph in the remaining graph. If this graph of contacts is triangle-free, then

$$
\tau(G)\le 2k+m-1 .
$$

In particular this proves Tuza's inequality if $m\le1$, with strict inequality when $m=0$.

**Proof.** An all-red triangle after deletion could have been added to $P$. A triangle with just one blue edge would be a forbidden private page. The packing number of the remainder is $b$, since any larger packing can be combined with the deleted members. Thus $\alpha(K)\le b$. Theorem 1 gives cost strictly below $2b$, using $3b/2<2b$ if there are no contacts. Pay the $3m$ deleted edges and use integrality. $\square$

## 2. The adaptive choice

Give the vertices of $G$ independent fair bits. Buy every blue edge whose ends agree. This costs $|B|/2$ in expectation. Every all-blue triangle is covered. A contact is missed precisely when both blue edges cross the cut. Its red edge then joins two vertices of the same bit, and its third vertex has the opposite bit. This occurs with probability $1/4$.

Let $H$ be the subgraph of $K$ induced by the missed contacts, and let $\mu(H)$ denote its matching number. For each pair in a maximum matching buy the shared edge of $G$. Pay one edge per remaining missed contact. With $n=|V(K)|$, the expected total cost is at most

$$
\frac{|B|}{2}+\frac n4-\mathbb E\mu(H).
$$

The point of waiting for the cut is that two nearby missed contacts can share the repair. We will prove that for $n>0$,

$$
\frac n2-2\mathbb E\mu(H)<\alpha(K).
$$

We first lower-bound the matching number by a degree sum on the realized graph $H$. Then we estimate that sum by studying pairs of contacts. Finally we compare the estimate with the independence bound of Heckman and Thomas.

## 3. A matching bound

For positive integers $i,j$ put

$$
w(i,j)=\frac1{\max(i,j)}
\begin{cases}
1 & \min(i,j)=1,\\
4/5 & \min(i,j)\ge2.
\end{cases}
$$

**Lemma 3.** In a triangle-free graph $H$, writing $d_u$ for the degree of $u$ in $H$, one has

$$
\mu(H)\ge\sum_{uv\in E(H)}w(d_u,d_v).
$$

**Proof.** If $u$ has degree one and neighbor $v$, match $u$ with $v$ and delete both. The edges deleted all touch $v$, each having weight at most $1/d_v$. The weights of the other edges cannot decrease. Induction therefore handles this case. Discard isolated vertices as needed.

With minimum degree at least two, assign $1/\max(d_u,d_v)$ to each edge. The sum at each vertex is at most one, so this is a fractional matching. A maximum fractional matching can be rounded retaining at least four fifths of its size in a triangle-free graph. We include the reason for this constant.

Take an extreme maximum fractional matching, which exists since the feasible polytope is compact. In a connected component of its strictly fractional edges the number of such edges is at most the number of vertices with tight degree constraints there. Otherwise a nonzero perturbation preserving the tight constraints is possible in both directions for sufficiently small magnitude, contrary to extremality. A vertex of fractional degree one in this component, meaning just one strictly fractional incident edge, is slack because it cannot touch an edge of weight one. Thus the component cannot be a tree, which would have at least two such vertices. It must have as many edges as vertices, with every vertex tight and of degree at least two within the component. It is a cycle. An even cycle would admit an alternating perturbation, so the cycle is odd and every edge has weight $1/2$. An odd cycle of length $\ell\ge5$ supplies $(\ell-1)/2$ matching edges, at least $4/5$ of $\ell/2$. Keep all edges of weight one. The rounded size is therefore at least the stated sum. $\square$

## 4. Conditional degrees

Fix an adjacency of $K$ between contacts $A=abc$ and $B'=abd$. They share $ab$ in $G$. Write $i,j$ for their degrees in $K$, respectively. Both are missed with probability $1/8$. Indeed, the bit of $a$ determines all of $b,c,d$ when both are missed. The two prescriptions on $b$ agree because $ab$ has a fixed color. Condition on these misses and on the bit of $a$.

Every other neighbor of $A$ uses $ac$ or $bc$, and there is at most one neighbor on each. Every other neighbor of $B'$ uses $ad$ or $bd$, again with at most one per edge. No contact is common to the two lists, since $K$ is triangle-free. Call the third vertex of each of these other neighbors its tip. A tip must be outside $a,b,c,d$, since otherwise its triangle would meet both $A$ and $B'$ in edges. Within either list the tips are distinct. For example two neighbors $acx,bcx$ would share $cx$, giving a triangle of $K$ with $A$.

For each neighbor its two prescribed vertices already have the necessary relation for a miss. A miss now asks its tip to have a specified bit. These are independent fair events except when a tip appears in both lists. In that case the two events either agree or are complementary.

**Lemma 4.** A complementary pair is possible only when $ab$ is blue. At most one such pair occurs.

**Proof.** If the two sides supporting the repeated tip $x$ have a common endpoint $p$, the two new triangles have $px$ in common. Both prescriptions on $x$ ask for equality with $p$ if $px$ is red and inequality if it is blue. Hence the events agree.

Otherwise take the two supporting sides to be $ac,bd$ by relabeling. The edges $ax,bx,cx,dx$ all exist. The triangle $abx$ cannot be a contact, since it would form a triangle of $K$ with $A,B'$. It is therefore all blue. If $ac$ were blue, then $bc$ would be red in $A$ and $cx$ would be red in $acx$. This gives two red edges in $bcx$, which is impossible. Thus $ac$ is red, and likewise $bd$ is red. Each of $A,B'$ has only one red edge, so there can be at most one complementary pair. $\square$

**Lemma 5.** Given that $A,B'$ are missed, the expected value of $w(d_A,d_{B'})$ for their degrees in $H$ is at least the following entry, according to the color of $ab$.

| $i,j$ in $K$ | Blue | Red |
| --- | ---: | ---: |
| $1,1$ | $1$ | $1$ |
| $1,2$ | $3/4$ | $3/4$ |
| $1,3$ | $7/12$ | $7/12$ |
| $2,2$ | $1/2$ | $3/5$ |
| $2,3$ | $13/30$ | $39/80$ |
| $3,3$ | $3/8$ | $33/80$ |

**Proof.** The conditional degrees are one plus the counts of successful tip tests in lists of lengths $i-1,j-1$. Let $p$ count repeated tips with agreeing tests, $a_0$ those with complementary tests. We have $a_0\le1$ and $p+a_0\le\min(i,j)-1$. For a red adjacency take $a_0=0$.

Here is the full calculation. Let $L,M,U,V$ be independent binomial variables with success probability $1/2$ and numbers of trials $i-1-p-a_0,j-1-p-a_0,p,a_0$, respectively. Evaluate

$$
\mathbb E w(1+L+U+V,\ 1+M+U+a_0-V).
$$

For $i=1$ there is only the independent case. For $(i,j)=(2,2),(2,3)$, the three cases $(p,a_0)=(0,0),(1,0),(0,1)$ give respectively

$$
(3/5,7/10,1/2),\qquad(39/80,13/24,13/30).
$$

For $(3,3)$ the cases $(0,0),(1,0),(2,0),(0,1),(1,1)$ give

$$
33/80,\quad 9/20,\quad 31/60,\quad 3/8,\quad 23/60 .
$$

For example with four distinct tips the two counts have probabilities $(1,2,1)/4$ each, giving $(1+4/2+2/3+4\cdot 2/5+5\cdot 4/15)/16=33/80$. Taking minima proves the table. $\square$

## 5. From local savings to a cover

For each degree $i=1,2,3$ put

$$
z_1=1/6,\qquad z_2=7/120,\qquad z_3=0 .
$$

The table in Lemma 5 is bounded below entry by entry by

$$
\frac38+z_i+z_j+\frac3{80} \mathbf 1_{ab\text{ red}}.
$$

This separates a uniform payment per adjacency from contributions at its two endpoints. The red bonus uses the absence of complementary tests. Each degree-three vertex has one red adjacency, so at least half the number of degree-three vertices is a lower bound on the number of red adjacencies.

Work within one nontrivial connected component of $K$, using $n_i$ for its degree counts, $n$ for its order and $m$ for its size. Write $H$ for the missed subgraph in that component. Since each adjacency occurs in $H$ with probability $1/8$, linearity of expectation and Lemma 3 give

$$
2\mathbb E\mu(H)\ge
\frac14\left(\frac38m+\frac{n_1}6+\frac{7n_2}{60}+\frac{3n_3}{160}\right).
$$

Substituting $2m=n_1+2n_2+3n_3$ gives

$$
\frac n2-2\mathbb E\mu(H)
\le \frac{79}{192}n_1+\frac{181}{480}n_2+\frac{227}{640}n_3 .
$$

Use the [theorem of Christopher Carl Heckman and Robin Thomas](https://thomas.math.gatech.edu/PAP/514.pdf#page=1), [Discrete Mathematics 233 (2001), 233–237](https://doi.org/10.1016/S0012-365X(00)00242-9). Its hypotheses are exactly triangle-freeness and maximum degree at most three. In a connected component the independence number is at least

$$
\frac{4n-m-\lambda}{7}
=\frac12 n_1+\frac37 n_2+\frac5{14}n_3-\frac{\lambda}{7}.
$$

Here $\lambda$ equals one for a difficult component as defined there and zero otherwise. When $\lambda=0$, all three coefficients are strictly greater than the respective ones above.

For completeness, a difficult component has blocks that are pentagons, copies of the graph obtained from a four-clique by subdividing two opposite edges twice each, or bridges connecting such blocks. The nonbridge blocks are vertex-disjoint by the degree bound. A pentagon contributes five degree-two vertices before adding bridges, and each subdivided clique contributes four. If there are $t$ nonbridge blocks, then the $t-1$ bridges use two degree-two vertices each. Consequently $n_1=0$ and $n_2\ge2t+2$.

The coefficient advantage at degree two is

$$
\frac37-\frac{181}{480}=\frac{173}{3360}.
$$

Since $n_2\ge4$, this advantage alone more than absorbs $1/7$. Every nontrivial component therefore gives a strict inequality. For an isolated contact the corresponding comparison is $1/2<1$. Matching and independence numbers add over components, regardless of how the cut events in different components depend on one another. This proves the required estimate and Theorem 1. $\square$
