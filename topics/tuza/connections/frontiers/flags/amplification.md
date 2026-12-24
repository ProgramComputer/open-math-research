# What a rooted flag can see at an integral failure

**Proposed reduction, 24 December 2026.** Independent review pending. No Lean or Rocq verification. All graphs are finite, simple and undirected. Write $k=\nu$ for the maximum number of edge-disjoint triangles and $t=\tau$ for the minimum number of edges hitting all triangles. The signed deficit is $\Delta=t-2k$. The [original conjecture](https://doi.org/10.1007/BF01787705) says that $\Delta\le0$.

## Two root samplers

Mark both a maximum triangle packing $P$ and a minimum triangle cover $C$, assuming $k>0$. Let $A$ be the union of the packed edges. Use two experiments on the same marked graph.

* Root at a uniformly chosen member of $P$. Let $u$ be the expected number of its edges in $C$.
* Root at a uniformly chosen edge in $C$. Let $v$ be the probability that the root is in $A$.

Then

$$
u=\frac{|A\cap C|}{k},\qquad v=\frac{|A\cap C|}{t},\qquad
u-2v=\frac{|A\cap C|}{kt}\Delta.
\tag{1}
$$

As $|A\cap C|\ge k$ and $t\le3k$, even a one-unit failure gives $u-2v\ge1/(3k)$. Counting intersections in only one direction loses the normalizing factor. At fixed graph order $N$ the corresponding unconditioned edge statistic is

$$
\Pr(e\in C)-\frac23\Pr(e\in A)=\frac{\Delta}{\binom N2}
$$

for a uniform vertex pair $e$. The usual error from allowing two fixed-size samples to intersect is $O(1/N)$, by the union bound on colliding pairs of labels. This exceeds the direct unconditioned effect of one edge. A limit inequality with no rate need not detect a violation.

The next construction separates these two regimes. It also shows why an actual finite flag certificate with error $O(1/N)$ on the normalized unconditioned edge statistic **would suffice** for the full problem. The point is to amplify a fixed violation first. The two-root statistic needs no quantitative error rate at all.

## Amplification

Fix any graph $F$ on $r\ge3$ vertices having a triangle. Choose a prime $p>\max(r,3)$, fixed throughout. There are constants $c,C>0$ and graphs $G_N$ on

$$
N=2p^3 q,\qquad q\to\infty\text{ through odd integers},
$$

with the following properties.

1. Each $G_N$ is an undirected Cayley graph, hence regular, with degree $(1/(2p)+o(1))N$ and diameter two.
2. For every set of at most $c\sqrt{\log N}$ distinct prescribed vertices and every binary pattern on them, at least $N^{1/2}$ outside vertices have exactly that adjacency pattern. For each **fixed** pattern size the lower bound is $N^{1-o(1)}$, uniformly in the choices.
3. There is a scale $M_N$ with $N^2\exp(-C\sqrt{\log N})\le M_N=o(N^2)$ such that

$$
\nu(G_N)=M_N\nu(F)+o(M_N),\qquad
\tau(G_N)=M_N\tau(F)+o(M_N).
\tag{2}
$$

4. In the ordinary dense graph limit the graphs tend to $p$ disjoint balanced complete bipartite components of equal order. For **every** choice of an optimal packing and cover, both edge markings have density tending to zero.

Thus a fixed failure would imply violations of size at least $N^2\exp(-C'\sqrt{\log N})$ in this class. Here the constants and the limiting number of components may depend on the fixed seed. One may replace the degree condition by positive limiting density depending on the sequence. An upper bound $\Delta=O(N^{2-\epsilon})$ for any fixed $\epsilon>0$ on each such class would suffice for all graphs. Alternatively a uniform asymptotic inequality $u\le 2v+o(1)$ on these sequences would suffice. Indeed (1) and (2) imply $\liminf(u-2v)\ge\Delta(F)/\tau(F)>0$ for a violating seed.

[Magicalliuning, 12 December 2026, §§1–4](https://gist.github.com/Magicalliuning/711a942bbf1b7dd3192f7d9d9dfae4ee/792f5a28046f6ccc610db2b90a567ae73121d906) gave the exact Heisenberg lift, the diameter-three reduction and a power-saving test at exponent $5/3$ on a specified cubic surface. The Behrend amplification in that note credits the earlier [TUZA-19 normalization](https://github.com/pappa211/ai-math-experiments/blob/4b02313337a0d95f3da9c6a99cbd991f50f821c0/problems/TUZA-19/notes/root_batched_universal_tf_nonwke.md). Here the Heisenberg factor stays fixed. A second cyclic coordinate carries the slopes. A parity coordinate supplies the dense triangle-free background. Sparse random changes to generators supply the extension property. We change the class of groups and generators. This does not improve the exponent *on the earlier cubic surface*.

## Exact copies and dense padding

Let $H$ be the group of triples over $\mathbb F_p$ with product

$$
(x,y,z)(a,b,d)=(x+a,y+b,z+d+3(xb-ya)).
$$

Bilinearity gives associativity, the identity is zero and inverses are negations. For a label $i\in\lbrace 1,\ldots,r\rbrace$ write $m_i=(i,i^2,i^3)$ and $s_{ij}=m_i^{-1}m_j=(j-i,j^2-i^2,(j-i)^3)$. The first two coordinates recover $j-i$ and $j+i$ for $i\ne j$, hence recover $i,j$. For $w=s_{ij}s_{ab}$ the central identity from the cited lift, obtained by expanding the product, is

$$
w_z-w_x^3=6(j-i)(b-a)(a-j).
$$

Thus a product of two such nontrivial steps can be another step only when $j=a$.

Use a set $B\subseteq[0,q/(2r))$ of integers with $|B|\ge q\exp(-O_r(\sqrt{\log q}))$ such that for $a,b>0$ integers with $a+b\le r$ the only solutions of $as+bt=(a+b)u$ in $B$ are $s=t=u$. We briefly recall the standard sphere proof used in the cited note. Let $l=\lceil\sqrt{\log q}\rceil$ and $d=\lfloor q^{1/l}\rfloor$. Use $l$ digits in base $d$ in $[0,\lfloor d/(3r)\rfloor)$. For large $q$ these numbers are below $q/(2r)$ by the geometric sum, and there are no carries in the equations. Keep a largest class with common sum of squares of digits. It has at least $\lfloor d/(3r)\rfloor^l/(1+ld^2)$ elements, which gives the claimed lower bound. Strict convexity of squared norm gives the required property. If necessary thin the set to at most $\lfloor q\exp(-\sqrt{\log q})\rfloor$, retaining the stated lower bound with a changed constant. This makes $|B|=o(q)$.

Use the product group $\Gamma=H\times\mathbb Z/q\times\mathbb Z/2$. With right multiplication for edges, first take the symmetric generator set

$$
\lbrace (s_{ij},(j-i)b,0):ij\in E(F)\text{ in either orientation},\ b\in B\rbrace.
$$

For every $g\in\Gamma$ and $b\in B$ the map $i\mapsto g(m_i,ib,0)$ gives a copy of $F$. Every directed edge determines $i,j$ uniquely by its first factor. It then determines $b$ uniquely because $|(j-i)(b-b')|<q$ for any two slopes. The starting vertex recovers $g$, and reversal leaves that translate unchanged. Each edge belongs to one copy. Following two consecutive sides of a triangle, the central identity forces the roles to compose, so the three distinct roles form a triangle of $F$. After ordering the roles $i<j<k$ the three slopes obey

$$
(j-i)s+(k-j)t=(k-i)u\pmod q.
$$

Both sides are less than $q$, so all slopes are equal. The translating element then agrees on all three edges. Both integer optima therefore add across the $M_N=N|B|$ copies. They are $M_N$ times their values on $F$.

Add every generator of parity one with first field coordinate zero. These are all cross edges of $p$ complete bipartite components, one for each value of the first field coordinate. The two sides are parity classes. Each original generator has parity zero and changes that coordinate. A triangle using a new edge must use two by parity, forcing an original edge between vertices of the same first coordinate, which is impossible. This padding changes neither optimum.

## Sparse perturbation

Let $\rho=\exp(-K\sqrt{\log N})$ with $K$ fixed large enough that $\rho N^2=o(M_N)$. For each inverse class of nonidentity elements independently, toggle its generator status with probability $\rho$. At most $o(M_N)$ undirected edges change with probability tending to one, since their expected number is at most $\rho\binom N2$. Each edge edit changes either optimum by at most one. This proves (2) and the degree and limit claims.

Fix $a$ distinct roots $v_i$, where $1\le a\le c\sqrt{\log N}$. For a potential extension $y$ outside the roots, its $a$ tests involve inverse classes of $v_i^{-1}y$. Direct equalities are impossible for distinct roots. A collision with an inverse forces $2y_q=(v_i)_q+(v_j)_q$ in the cyclic coordinate of odd order. This rules out at most $2p^3\binom a2$ vertices. For every remaining $y$ the chance of any specified pattern is at least $\rho^a$. For a fixed candidate $y$, at most $2a^2$ other candidates can share an inverse class with it, by solving $v_i^{-1}y=(v_j^{-1}y')^{\pm1}$. Greedy selection leaves at least $N/(6a^2)$ independent tests for all large $N$.

Choose $c>0$ with $Kc<1/4$. The sum of the independent success indicators has mean $\mu\ge N\rho^a/(6a^2)\ge N^{3/4}/(6a^2)$. The probability of fewer than $\mu/2$ successes is at most $\exp(-\mu/8)$ by the elementary Chernoff bound. Indeed, using the exponential of the negative sum and Markov's inequality gives $\exp((1/2+e^{-1}-1)\mu)$. A union bound over at most $\sum_{a\le c\sqrt{\log N}}(2N)^a$ lists and patterns gives all the required lower bounds simultaneously. For fixed $a$ we have $\mu=N^{1-o(1)}$. In particular each pair has a common neighbor, and there are nonadjacent pairs. Thus the diameter is two.

## Which information disappears

Fix $p$ large enough for two different seeds and use the same $q$. For any bounded number of uniformly sampled distinct vertices, the distributions of the marked induced graphs for the two seeds differ by $o(1)$ in total variation. Couple by identical sampled labels. Away from the $o(N^2)$ edited, copied and marked pairs the adjacency and marks are identical. This works for a marked packed triple relation too, since its presence requires marked packing edges. It applies in particular to seeds $K_4$ and $K_3$, whose limits of $t/k$ are two and one. If a violating seed exists, it gives the same limiting distributions with ratio strictly greater than two.

There is also a conditional statement. Choose a uniform packed triangle or a uniform cover edge, and then sample any fixed number of extra vertices uniformly without replacement. Ignore the marks *within* the root, except the one defining the sampler. With probability $1-o(1)$ all root vertices have equal parity and distinct first field coordinates. To see this, at most the number of edits many packed triangles use an edited edge. For covers, any cover must buy at least $M_N\tau(F)$ minus the number of edits among the original copied edges, by restricting to the old graph and adding the deleted edges back to the purchases. By (2) all but $o(M_N)$ cover edges are copied edges. For packings and covers the $o(M_N)$ exceptions therefore have vanishing sampling probability.

At every vertex the number of copied neighbors is $2|E(F)||B|=o(N)$, and the number of edit neighbors is uniformly $o(N)$ by translation symmetry. Aside from the exceptional marks described above, every marked pair is copied. The set of vertices with at least $\epsilon N$ incident exceptional marks has size $o(N)$ for each fixed $\epsilon>0$. Its incident copied edges number $o(N)|B|=o(M_N)$, so the chance of sampling a root touching this set is $o(1)$. Consequently the probability of seeing any deviation from the bipartite background or any mark involving the extra vertices tends to zero. The remaining distribution depends only on $p$ and the type of root, by symmetry of the bipartite components.

Thus even this conditional experiment loses the seed after discarding the mutual marks on the root. Keeping both root samplers **with** those marks, as in (1), retains the ratio exactly. The open step is proving a compatible inequality for those two samplers. Neither construction excludes use of exact finite identities, singular conditioning or nonlocal optimality. The constructed graphs need not be edge-minimal failures.
