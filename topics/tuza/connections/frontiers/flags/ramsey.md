# A Ramsey bound for the additive error in fractional triangle packing

**Partial theorem toward [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343), 24 December 2026.** [Independent agent-assisted review](review/README.md) passed. Lean checks the [finite estimate](../../../ramsey-cover/README.md). The corollaries here are written arguments. The full conjecture asks about the *integral* triangle packing number. The estimates below use the *fractional* packing number.

## Result

Write $a(m)$ for the least independence number of a triangle-free simple graph on $m$ vertices, with $a(0)=0$. Let $G$ be a finite loopless multigraph. A triangle consists of three different vertices and one edge copy on each of the three pairs. Write $t=\tau(G)$ for the minimum number of edge copies meeting every triangle. Let $x=\nu^{\ast}(G)$ be the maximum total nonnegative weight on triangles when the weights on triangles containing each fixed edge copy sum to at most one. Put $D=2x-t$. We claim

$$
4D\ \ge\ a(\lceil t/2\rceil).
\tag{1}
$$

Consequently $D=\Omega(\sqrt{x\log x})$ as $x\to\infty$. The dependence on $x$ is optimal up to constant factors, even on simple graphs. No constant is claimed sharp. [Chapuy, DeVos, McDonald, Mohar and Scheide](https://doi.org/10.1137/100803869) prove a square-root saving and supply the upper example with an extra square root of a logarithm. Their [arXiv version, §2, pp. 6–9](https://arxiv.org/pdf/1012.0372v2#page=6) explains why using a stronger bound on independent sets in their argument alone would leave a gap.

The idea is to combine two different arguments. In [Liu and Zeng, v1, §3, Case 1, equations (3)–(6), pp. 6–7](https://arxiv.org/pdf/2610.15539v1#page=6), the edges with the $t$ largest fractional weights control the total weight on the remaining edges. In [Chapuy et al., proof of Theorem 2.3, p. 7](https://arxiv.org/pdf/1012.0372v2#page=7), an auxiliary triangle-free graph encodes conflicts between edges of weight exactly one half. Here we take a cut of the first $t$ edges before testing conflicts. Edges of many weights can enter the same test. We charge heavy exceptions and additional purchases against one common budget.

## Ranked weights

By finite linear programming duality, there is a nonnegative function $f$ on edge copies of sum $x$ with $\sum_{e\in T} f(e)\ge1$ for each triangle $T$. We may suppose $f\le1$. Write the weights as $f_1\ge\cdots\ge f_m$. A uniformly random bipartition puts each edge across it with probability one half, so deleting the noncrossing edges of a suitable cut gives $2t\le m$. Assume $t>0$, since otherwise (1) holds. The edges with weight at least $1/3$ meet every triangle. Hence $f_t\ge1/3$.

We give Liu and Zeng's comparison for the present multigraph setting. For $0\le s\le1/3$, buy all copies of weight at least $(1-s)/2$. Also buy the noncrossing copies of weight in $[s,(1-s)/2)$ at a cut that puts at least half of these copies across it. A triangle left over cannot have all three copies crossing. One weight must therefore be less than $s$, and the other two are less than $(1-s)/2$, an impossibility. Thus

$$
2t\le |\lbrace e:f(e)\ge(1-s)/2\rbrace|+|\lbrace e:f(e)\ge s\rbrace|.
$$

If $2f_i+f_{2t+1-i}<1$ for some $1\le i\le t$, choose $s$ strictly between $f_{2t+1-i}$ and $1-2f_i\le1/3$. The right side is then at most $(i-1)+(2t-i)$, a contradiction. So $2f_i+f_{2t+1-i}\ge1$.

Let $B$ be the first $t$ copies and $R$ the rest. With $u_{+}=\max(u,0)$ this gives the joint budget

$$
D\ \ge\ \sum_{e\in R} f(e)+\sum_{e\in B}(2f(e)-1)_{+}.
\tag{2}
$$

Indeed, write $D$ as $\sum_{i\le t}(2f_i-1)+2\sum_{i>t} f_i$. Each negative term from the first sum is offset by the paired term in one copy of the second sum, and all paired indices are distinct.

## A cut followed by a conflict test

Fix a cut with at least $b=\lceil t/2\rceil$ copies from $B$ across it, and keep exactly $b$ of these as candidates $Q$. For each $0<z<1/4$ define

$$
L=\lbrace e\in R:f(e)<z\rbrace,\quad p=|R\setminus L|,\quad
Q'=\lbrace e\in Q:f(e)\le1-2z\rbrace,\quad h=|Q\setminus Q'|.
$$

Form a simple graph $J$ on $Q'$ by joining two copies if together with a copy in $L$ they form a triangle. No adjacent pair is parallel. In a triangle of $J$, the three underlying edges would be different, pairwise intersecting edges of the cut, so they would be three spokes at one vertex. The other endpoints would form a triangle with all copies in $L$. Its weight would be less than $3z<1$. Thus $J$ is triangle-free.

An independent set $I$ of $J$ leaves $L\cup I$ triangle-free. Three copies in $I$ cannot form a triangle because they all cross the same cut. Two copies in $I$ cannot form a triangle with one in $L$ by independence. A triangle with two copies in $L$ and one in $I$ would have weight strictly less than $2z+(1-2z)=1$. Three copies in $L$ were already excluded. Buying all copies outside $L\cup I$ therefore gives $t\le t+p-|I|$. Hence $p\ge\alpha(J)$. Add $h$ isolated vertices to $J$ to see that

$$
p+h\ \ge\ a(b).
\tag{3}
$$

Integrate (3) over $0<z<1/4$. Each copy in $R$ contributes $\min(f(e),1/4)$ to the integral of $p$. Each copy in $Q$ contributes $(2f(e)-1)_{+}/4$ to the integral of $h$. The sum of these integrals is at most $D$ by (2), giving (1). Only finite step functions occur. Equivalently, sum the lengths of the intervals between consecutive thresholds.

## Consequences and sharp order

For triangle-free graphs, $a(b)=\Omega(\sqrt{b\log b})$ by the off-diagonal Ramsey upper bound of Ajtai, Komlós and Szemerédi, sharpened by [Shearer](https://doi.org/10.1016/0012-365X(83)90273-X). For example, [equation (1) on page 2 of Kim's paper](https://people.tamu.edu/~huafei-yan/Teaching/Math689/ramsey5.pdf#page=2) states $R(3,k)\le(1+o(1))k^2/\log k$. Taking $k=\lfloor\sqrt{b\log b}/2\rfloor$ makes the right side less than $b$ for sufficiently large $b$. As $x\le t$, (1) gives the asserted order of the saving.

For the converse use the example of [Chapuy et al., pp. 8–9](https://arxiv.org/pdf/1012.0372v2#page=8). By [Kim, Theorem 1.1](https://people.tamu.edu/~huafei-yan/Teaching/Math689/ramsey5.pdf#page=1) ([published paper](https://doi.org/10.1002/rsa.3240070302)), for every sufficiently large $q$ there is a triangle-free $q$-vertex graph $H$ with $\alpha(H)\le9\sqrt{q\log q}$. Add a universal vertex. All triangles contain it. A purchased edge of $H$ can be replaced by either incident spoke without increasing the cost. Thus $t=q-\alpha(H)$. Putting weight $1/2$ on every spoke gives $x\le q/2$, whereas (2) gives $x\ge t/2$. Consequently $x\sim q/2$ and $D\le\alpha(H)=O(\sqrt{x\log x})$.

The multigraph statement covers positive integer costs on edges of a simple graph, with the same costs as fractional packing capacities. Replace an edge by as many parallel copies as its cost. An integral cover can discard every partially bought bundle from its purchases, since a triangle with no fully bought bundle has a realization avoiding the cover. Fractional packings project by summing over realizations and lift by splitting each triangle weight equally among its realizations. Edges of cost zero can first be bought and removed. Arbitrary real costs are outside this claim.

For the original integral problem, putting $k=\nu(G)$ gives an exact sufficient condition

$$
8(x-k)\le a(\lceil t/2\rceil)\quad\Longrightarrow\quad t\le 2k.
$$

In particular, if $t\ge2k+1$ then $8(x-k)\ge 4+a(k+1)$. Monotonicity of $a$ follows by taking induced subgraphs. The missing bridge is a bound on the packing loss that applies to potential first failures. It cannot hold on all graphs. On $j$ disjoint four-cliques, $t=2j$, $k=j$ and $x=2j$ by placing weight $1/2$ on each triangle and summing the edge constraints. The loss is linear. This is a partial result only.
