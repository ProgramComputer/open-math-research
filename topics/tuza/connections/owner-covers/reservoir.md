# Why unrestricted alternating four-cliques cost more

26 December 2026 UTC. Proposed obstruction to a strengthening used in the [Tuza investigation](https://github.com/ProgramComputer/open-math-research/issues/343). No Lean or Rocq verification or priority claim.

## 1. Statement and purpose

Color some edges of a finite simple graph $G$ blue, forming a set $B$, and the others red. Suppose every triangle has at least two blue edges. A **contact** is a triangle with exactly two blue edges. Write $K$ for the graph on contacts joined by edge intersection. Its independence number $\alpha(K)$ counts the largest packing of edge-disjoint contacts. Let $\tau(G)$ be the minimum number of edges meeting every triangle and $\nu(G)$ the maximum number of edge-disjoint triangles of any kind.

The [adaptive estimate](adaptive.md) and [parity estimate](parity.md) give sufficient conditions for $2\tau(G)\le |B|+\alpha(K)$. The following family shows the need for additional information even when each edge is in at most two contacts.

**Theorem 1.** There are such colored graphs with $K$ the disjoint union of $p$ copies of $K_4$, with $p$ tending to infinity, and

$$
2\tau(G)=|B|+(3/2+o(1))p .
$$

Since $\alpha(K)=p$, the proposed unrestricted inequality fails. The coefficient $3/2$ of this additive correction is best possible for this family of contact graphs. The upper bound with coefficient $3/2$ follows already from the independent cut in [the parity argument](parity.md#2-a-local-rank-test), selecting no blocks.

The construction has $|B|/\nu(G)$ tending to three, but it will not use $B$ as the support of a triangle packing. In fact the graphs have $\tau(G)/\nu(G)$ tending to $3/2$. This does not disprove Tuza's conjecture or decide whether the extra packing hypotheses in the pageless application suffice.

### How to force a cut

A **block** here is a four-clique with two disjoint red edges. The blue edges form a four-cycle. An isolated block can be covered with two edges. If we prescribe a cut of its vertices and insist on buying all blue edges whose ends lie on the same side, the minimum cost becomes

| Split of the four vertices | Cost |
| --- | ---: |
| $2+2$ | $2$ |
| $3+1$ | $3$ |
| $4+0$ | $4$ |

In a balanced split the required edges are either absent or form a pair of opposite blue edges. In the first case take both red edges. In the second case the required edges already cover the block. A three-one split requires two adjacent blue edges. They miss just one face. These facts give the table, including minimality since two edges are needed for any block.

A random independent cut costs $11/4$ per block in expectation. First we arrange many blocks so that **every cut** has almost this much cost on average, even though the blocks have disjoint edge sets. Then we add a large blue clique and blue links to it. The clique makes an economical cover behave almost like a cut. The links ensure that almost every required blue edge in the table really must be bought. We count costs with errors smaller than the number of blocks, since that is the scale of the additive correction.

## 2. Size choices and the block family

Use an integer parameter $h$ tending to infinity. Our sizes are

$$
d=h^4,\quad n=h^{11},\quad t=h^{10},\quad P=nd=h^{15},\quad L=nt/d=h^{17}.
$$

The blocks use a set $V$ of $n$ vertices, with typical degree of order $d$. We will use a clique $X$ of $t$ further vertices and make each potential link between $V$ and $X$ available with probability of order $1/d$. Thus the number of links will have order $L$. Each blue block edge will have order $t/d^2=h^2$ chances to lie in a triangle through the clique. The errors from the possible imbalance of the clique partition will cost order $(n/d)^2=h^{14}$, below $P$. These comparisons motivate the sizes.

**Lemma 2.** On $V$ there is a family of $p=(1-o(1))P$ four-element sets satisfying the following properties.

1. Each vertex occurs in at most $8d$ sets.
2. Any two sets meet in at most one vertex. There are no three distinct sets meeting pairwise at three distinct vertices.
3. Every partition of $V$ into two parts gives total cost at least $(11/4-o(1))p$ in the table above.

**Proof.** Choose $P$ independent uniform four-element sets. Each vertex count has mean $4d$. The estimate $\mathbb E\thinspace 2^{\mathrm{count}}\le e^{4d}$ bounds the probability of a count above $8d$ by $e^{4d}2^{-8d}$. Even after multiplying by $n$ this tends to zero.

The expected number of pairs sharing at least two vertices is $O(P^2/n^2)=O(d^2)$. For three sets with distinct pairwise intersection witnesses there are at most $n^3$ ordered witness triples. Each set must contain two particular vertices, so the expected number is $O(P^3/n^3)=O(d^3)$. Both quantities are $o(P)$, and with probability tending to one their sum is at most $h^{14}$ by Markov's inequality.

For a fixed partition with one part of proportion $z$, sampling the four vertices with replacement gives expected cost

$$
2+4z(1-z)\big(z^2+(1-z)^2\big)+2\big(z^4+(1-z)^4\big)
=4-4z(1-z)-4z^2(1-z)^2 .
$$

The expression is minimized at $z=1/2$, where the expected cost is $11/4$. Sampling without replacement changes it by $O(1/n)$ because the probability of any repetition is at most $6/n$. The independent costs lie in $[2,4]$. For each partition the probability that the total falls more than $P/h$ below its expectation is at most $\exp(-cP/h^2)$ for an absolute $c>0$. For instance, subtract each cost from its mean and call the result $Y$. For $0\le s\le1/2$, the inequality $e^{sY}\le1+sY+s^2Y^2$ gives $\mathbb E e^{sY}\le e^{4s^2}$. Apply Markov's inequality to the product of the exponential factors with $s=1/(8h)$.

There are at most $2^n$ partitions and $P/h^2=h^{13}$, so all requirements hold simultaneously with probability tending to one. Remove at most one set per offending pair or triple until none remains. Every sum of costs decreases by at most $4h^{14}=o(P)$. This proves the lemma. $\square$

Make each set a block by choosing any pair of disjoint red edges. Denote the resulting graph on $V$ by $J$ and its blue edge set by $E_b$. Its maximum degree is at most $24d$. Every triangle of $J$ lies inside one block. Indeed two edges in the same block determine a face there, and three edges in distinct blocks would give a forbidden triple of sets. Thus $J$ has precisely the four contacts per block and no other triangles.

## 3. Adding the clique and its links

Add the blue clique on $X$, disjoint from $V$. For each $x\in X$ we will choose $N_x\subset V$ and add blue links from $x$ to $N_x$. We require that $J[N_x]$ contain no red edge and that its blue edges form a matching, possibly empty. The first property prevents any further contact. The second makes the triangles through $x$ with a blue block edge disjoint in their links.

For $S\subset V$, $F\subset E_b$, $Y\subset X$ define

$$
A(S,Y)=\sum_{x\in Y}|N_x\cap S|,\qquad
C(F,Y)=\sum_{x\in Y}|\lbrace uv\in F: u,v\in N_x\rbrace|.
$$

The first count controls how many links can be left on one side of a partition. The second counts the opportunities to enforce purchases of blue block edges. We need uniform estimates because the partition and omitted edges can depend on the full graph.

**Lemma 3.** There are sets $N_x$ with the two required properties, numbers $a_v\in[c/d,1/d]$ for $v\in V$ and $b_e\in[c/d^2,1/d^2]$ for $e\in E_b$, for some absolute constant $c>0$, satisfying

$$
\left|A(S,Y)-|Y|\sum_{v\in S}a_v\right|\le h^{29/2},\qquad
\left|C(F,Y)-|Y|\sum_{e\in F}b_e\right|\le h^{33/2}
$$

for all $S,F,Y$. Each pair $x,y$ of distinct clique vertices satisfies $|N_x\cap N_y|\le 2n/d^2$.

**Proof.** At each $x$ mark vertices in $V$ independently with probability $1/d$, using independent trials over all $nt$ positions. Retain a marked vertex if it has no marked red neighbor and at most one marked blue neighbor in $J$. Let $N_x$ be the retained set. These sets meet both requirements. Let $a_v$ be the probability of retaining $v$ and $b_e$ the probability of retaining both ends of $e$, for any fixed $x$. To get the lower bounds, mark the specified vertex or the two ends of the blue edge and leave all other neighbors of the specified vertices unmarked. There are at most $48d$ such neighbors. Thus any fixed positive $c$ below $(1-1/d)^{48d}$ for all large $d$ works. The intersection count is bounded above by the number marked in both trials, with binomial mean $n/d^2=h^3$. The same exponential estimate as in Lemma 2 and a union bound over $t^2$ pairs give the stated bound with probability tending to one.

We give the concentration details for the two families of counts. A change of one mark could affect many other vertices, so first restrict to the event $\mathcal E$ that no vertex in any trial has more than $r=\lceil\log h\rceil$ marked neighbors. The probability of its complement is at most

$$
nt\binom{24d}{r}d^{-r}\le nt(24e/r)^r,
$$

which tends to zero faster than any inverse power of $h$.

For two marking arrays in $\mathcal E$ differing in $k$ positions, the retained sets differ in at most $(1+r)k$ positions altogether. A changed retention status outside those $k$ positions must be at a vertex marked in both arrays and adjacent, in that trial, to a changed mark. At most $r$ such vertices occur per changed mark. Since the retained edges are a matching, the two counts $A(S,Y)$ and $C(F,Y)$ each change by at most $Dk$, for $D=2(1+r)$. Every gained or lost edge has a vertex whose retention changed.

For either count $f$ extend its restriction to $\mathcal E$ to a function on all arrays by taking at $w$ the minimum of

$$
f(w')+D\thinspace \mathrm{dist}(w,w')
$$

over $w'\in\mathcal E$, where distance counts differing positions. Clip the result to $[0,nt]$. This extension agrees with $f$ on $\mathcal E$ and changes by at most $D$ when a single mark changes. Its expectation differs from the original by at most $nt\thinspace \Pr(\mathcal E^c)=o(1)$.

Expose the $nt$ marks one by one. Each increment of the conditional expectation of the extended count is $(I-1/d)\delta$, where $I$ is the next mark indicator and $\delta$ is the difference of the two possible conditional expectations given the marks so far. Using the same remaining trials gives $|\delta|\le D$. The increment thus has conditional mean zero and second moment at most $D^2/d$. The exponential estimate used in Lemma 2 bounds its conditional exponential moment at $s$ by $\exp(s^2D^2/d)$ for $|s|\le1/D$. Successive conditioning and Markov's inequality bound the probability of deviation by at least $u$ on either side by

$$
2\exp\big(-u^2/(4LD^2)\big)
$$

when $u\le 2LD$, by taking $s=\pm u/(2LD^2)$.

Use $u=h^{29/2}/2$ for the link counts. The exponent has order $h^{12}/(\log h)^2$, whereas the number of tests is at most $2^{n+t}$. Use $u=h^{33/2}/2$ for edge counts. The exponent has order $h^{16}/(\log h)^2$ and there are at most $2^{4p+t}$ tests. Both union bounds tend to zero. Finally intersect the resulting event with the single event $\mathcal E$ and the common-neighbor bound. On this intersection the original counts satisfy all required inequalities, because their expectations are precisely the displayed main terms. $\square$

## 4. An economical cover induces a partition

Fix the graph constructed with Lemma 3. Write $q=A(V,X)$ for its number of links, so $q=O(L)$ and $|B|=4p+q+\binom t2$. Its contacts are exactly those of $J$. Consider a minimum cover. We call the edges it contains bought and call the others kept. The kept graph is triangle-free. The independent cut argument of Section 1 gives

$$
\tau(G)\le \tfrac12\binom t2+q/2+11p/4.
\tag{1}
$$

Indeed buy the blue edges whose endpoints have equal bits and complete the block purchases according to the table. Every triangle outside a block is all blue, so it has a purchased edge.

Let $m$ count the kept edges within $X$, and set $D_0=t^2/4-m$. Choose a vertex of maximum degree $\Delta$ in this kept graph on $X$ and let $X_1$ be its neighborhood in $X$. Put $X_2=X\setminus X_1$. Then $X_1$ is independent. If $m_2$ counts kept edges in $X_2$ we have

$$
m+m_2\le \Delta(t-\Delta)\le t^2/4,
$$

by summing degrees in $X_2$. Thus $D_0\ge0$, both part sizes differ from $t/2$ by at most $\sqrt{D_0}$, and the number of pairs between the parts whose edges were bought is at most $2D_0$. For this last bound subtract $m-m_2$ from $\Delta(t-\Delta)$ and use $m_2\le D_0$. Purchases in the clique alone cost

$$
\binom t2-m=\tfrac12\binom t2+D_0-t/4 .
$$

By (1) this forces $D_0=O(L)=o(t^2)$. In particular both parts have size at least $t/3$ for large $h$.

Assign each $v\in V$ to the part where it has more kept links, breaking ties arbitrarily. Write $V_i$ for the vertices assigned to $X_i$. For a vertex $v$ let $k_v$ and $j_v$ count its kept links in its assigned and other part, respectively, so $k_v\ge j_v$. Let $a'_v$ count **all** its links in the assigned part and put

$$
R=\sum_{v\in V}(a'_v-k_v).
$$

This counts the purchased links to the assigned part. We need to show that $R$ is small. An imbalance of the two parts, or kept links on the other side, could conceal large purchases. The next estimate controls both effects.

**Lemma 4.** If $b_0$ counts the purchased edges in the blocks, then

$$
\tau(G)\ge \tfrac12\binom t2 +q/2+b_0+D_0/2+R/2-o(P).
\tag{2}
$$

In particular $R=O(P)$.

**Proof.** By the uniform link estimates for $A(V_i,X_i)$ and $A(V,X)$ in Lemma 3,

$$
\sum_v a'_v\le q/2+(n/d)\sqrt{D_0}+o(P).
$$

Every pair of kept neighbors of $v$ in opposite parts needs its clique edge bought. Each such pair belongs to at most $2n/d^2$ common neighborhoods on $V$, by Lemma 3. Therefore

$$
\sum_v k_v j_v\le (4n/d^2)D_0 .
$$

Take the constant $c$ of Lemma 3 and set $u=ct/(12d)$. On vertices with $k_v\ge u$, the sum of the $j_v$ is at most

$$
(4n/(d^2u))D_0 = O(h^{-3})D_0.
$$

For the remaining vertex set $Z$, use the uniform link estimate on $Z\cap V_i$ with $X_i$ for both $i$. Since $|X_i|\ge t/3$, it gives

$$
\sum_{v\in Z} a'_v\ge 4u|Z|-o(P).
$$

Consequently $R\ge 3u|Z|-o(P)$, whereas $\sum_{v\in Z}j_v\le u|Z|$. Thus $\sum_v j_v\le O(h^{-3})D_0+R/3+o(P)$.

The link purchases number $q-\sum_v a'_v+R-\sum_v j_v$. Add the purchases in the clique and blocks, and use

$$
(n/d)\sqrt{D_0}\le D_0/4+(n/d)^2,\qquad (n/d)^2=h^{14}=o(P).
$$

Since $t=o(P)$, for large $h$ this gives (2). Comparing with (1) proves the last assertion. $\square$

## 5. Recovering the forced block cost

For $i=1,2$ let $F_i$ consist of the kept blue block edges with both ends in $V_i$. Each triangle counted by $C(F_i,X_i)$ needs at least one link bought, since its block edge was kept. This link is a purchase to the assigned part. For a given $x\in X_i$ the relevant block edges form a matching inside $N_x$. No link serves two such triangles. Thus

$$
R\ge \sum_{i=1}^2 C(F_i,X_i)
\ge \frac{ct}{3d^2}\big(|F_1|+|F_2|\big)-2h^{33/2}.
$$

As $t/d^2=h^2$ and $R=O(h^{15})$, we obtain $|F_1|+|F_2|=O(h^{29/2})=o(P)$.

Temporarily buy these remaining edges. For the partition $V_1,V_2$ the block purchases now include every blue edge with ends on the same side. By Lemma 2 and the table, the total in the blocks after this change is at least $(11/4-o(1))p$. The additional purchases cost $o(p)$, so the original $b_0$ already satisfies this lower bound. Now (1) and (2) give

$$
\tau(G)=\tfrac12\binom t2+q/2+(11/4+o(1))p,
$$

which proves Theorem 1. $\square$

## 6. Scope of the obstruction

The link and block edge counts are $o(t^2)$. The largest packing has size $(1+o(1))t^2/6$. The upper bound follows by dividing the edge count by three. For the lower bound pack the clique recursively. Partition into three equal parts of size $s=\lfloor t/3\rfloor$ and at most two unused vertices. Number the vertices of each part by residues modulo $s$ and use the triangles $(i,j,i+j)$ with one vertex from each part, reducing the third coordinate modulo $s$. This covers all edges between the three equal parts exactly once. Recurse inside the parts until their sizes are less than three. At each depth the sum of part sizes is at most $t$, and at most twice that many edges are lost to unused vertices or final parts. There are $O(\log t)$ depths. This leaves only $O(t\log t)$ edges unpacked in the clique.

Hence $\tau(G)/\nu(G)\to 3/2$ and $|B|/\nu(G)\to3$. In particular the correction $\alpha(K)=p$ is much smaller than $\nu(G)$ in this construction. A [companion result](near-maximum.md) obtains the same obstruction with the blue edges forming the support of an asymptotically maximum packing. The [exact packing construction](exact-support.md) also rules out this stronger inequality at maximum size. The full packing number may still suffice for Tuza.


## 7. Supplementary finite checks

Use Python 3.10 or later with assertions enabled, the standard library and a shell with diff. Run from this directory.

~~~sh
python3 -B reservoir-check.py | diff -u reservoir-check.log -
~~~

Expect no differences. The [script](reservoir-check.py) checks all 16 block cuts and the powers used in the estimates. It also examines one block and a clique of order three, enumerating all 729 allowed link families. For each family it considers every triangle-free choice of kept clique edges and links and every possible maximum-degree vertex for the partition. It checks the bounds on part sizes, missing cross edges and opposite-side kept links. For the last charging inequality it allows every blue block edge that is compatible with the kept links, which gives the largest count to check. The [log](reservoir-check.log) records 160,572 such partitions. These tests are illustrations of the deterministic steps. The existence and asymptotic estimates follow from the written argument.
