# A sharp gap for degree-two triangle cover moments

**Result, 24 December 2026.** [Independent agent-assisted review](review/README.md) passed. No Lean or Rocq coverage. See the [construction](README.md), [related work](sources.md) and [Tuza #343](https://github.com/ProgramComputer/open-math-research/issues/343).

## Relaxation and statement

For each graph edge $e$ let $f_e=1$ mean the edge is omitted from a cover. On every set of at most three edge variables ask for an actual probability distribution on their Boolean values. The distributions must agree on common marginals. On the three edges of a triangle the distribution must give zero probability to omitting all three. Require the matrix of moments indexed by $1$ and all variables $f_e$ to be positive semidefinite. Its entries are the expectations of the products of the row and column indices. Minimize $\sum_e(1-\mathbb E f_e)$ and denote the value by $s(G)$.

This relaxation implies the usual degree-two sum-of-squares relaxation of the Boolean cover program with linear triangle inequalities. The extra condition on every triple is explicit. We do not assert consistency on larger sets, or a positive semidefinite matrix indexed by products of two variables.

**Proposition.** Among finite simple graphs with triangles, $\sup_G\tau(G)/s(G)=2$. The lower bound holds on the [locally optimal packing examples](README.md) simultaneously with $\tau(G)/|M|$ tending to three, $\nu(G)=3|M|/2$, and any prescribed lower bound on the number of triangles per edge.

The upper bound follows from [Krivelevich, Theorem 8](https://www.math.tau.ac.il/~krivelev/2.pdf#page=4). Indeed $1-\mathbb E f_e$ is a fractional triangle cover by each triangle distribution, so $\tau(G)\le 2\tau^{\ast}(G)\le 2s(G)$. These examples have the additional property $s(G)/\nu(G)\to1$. They obstruct a uniform improvement in rounding this cover relaxation alone. They satisfy Tuza's conjecture and do not obstruct a joint rounding proof that uses the actual packing number.

## Pulling back vertex cover distributions

Write $L=H\mathbin{\square}K_2$ and let $\pi$ exchange its layers. This is an automorphism that maps every label to a neighbor. Suppose $g_b$ records omission from a vertex cover of $L$. A new graph edge is always omitted. To an old edge starting at a point of type $s$ along label $b$ assign the omission indicator

$$
f_e=\begin{cases}
g_{\pi(b)} & s=1,\\
g_b & s=0\text{ or }2.
\end{cases}
$$

In each link triangle the two old edges map to adjacent labels since the same automorphism applies to both. In each old triangle the first two edges map to $b$ and $\pi(b)$, which are adjacent. Thus every triangle contains a pair whose simultaneous omission is forbidden by one edge constraint in $L$. Every label is used $3Nt^3$ times, so the cover objective is multiplied by exactly $3Nt^3$. The actual integral optimum is multiplied by this same factor by the exact formula in the [construction](README.md#the-two-exact-optima).

This substitution uses only copies of variables and constants. It therefore pulls back any consistent family of distributions on at most $k\ge3$ label variables, supported on the vertex cover conditions wherever applicable, to the same number of graph edge variables. The moment matrix pulls back by duplicating rows and columns and using the constant index for deterministic variables.

The substitution also preserves degrees of sum-of-squares certificates in the following sense. A pseudoexpectation of degree $d$ for vertex cover with Boolean equations and inequalities $1-g_b-g_c\ge0$ on edges yields a pseudoexpectation of degree $d$ for triangle cover with Boolean equations and linear inequalities $2-f_e-f_{e'}-f_{e''}\ge0$, provided we include $1-g_b\ge0$ among the vertex cover axioms. Each pulled-back triangle constraint is a vertex cover constraint plus a nonnegative term $1-f_{e''}$ after reordering. Products with squares of allowed degrees remain valid. This is a transfer, with no assertion here that these particular label graphs have large gaps at higher degrees.

## A label graph with small independent sets and nearly opposite neighbors

We use a forbidden-intersection argument of [Frankl and Wilson](https://doi.org/10.1007/BF02579457) and the vector method for vertex cover of [Kleinberg and Goemans](https://doi.org/10.1137/S0895480195287541).

Take a prime $p$ tending to infinity and put $m=p+\lfloor p^{3/4}\rfloor$. Use all $m$-subsets of a $2m$-set and join pairs meeting in $m-p$ elements. Their normalized sign vectors, with sign determined by membership, have inner product $-\lambda$ on each edge, where $\lambda=2p/m-1\to1$. Three unit vectors with pairwise inner product $-\lambda$ would have a sum with squared norm $3-6\lambda<0$ for large $p$. Thus the graph is triangle-free.

For each member $A$ of an independent family take the multilinear reduction, using $x_i^2=x_i$, of the polynomial over $\mathbb F_p$

$$
1-\left(\sum_{i\in A}x_i-m\right)^{p-1}.
$$

Evaluations at the incidence vectors of the family form the identity matrix. The only possible intersection sizes congruent to $m$ modulo $p$ are $m$ and $m-p$, since $m<2p$. The latter is excluded. Hence the family size is at most the number $\sum_{i=0}^{p-1}\binom{2m}{i}$ of multilinear monomials of degree at most $p-1$. Divided by $\binom{2m}{m}$ this tends to zero. In detail, put $d=m-p+1$. The ratio is at most

$$
p\prod_{j=1}^{d}\frac{m-j+1}{m+j}\le p\exp\left(-\frac{d^2}{2m}\right)=o(1).
$$

Choose a connected component $H$ with at most the overall independence ratio. As in the [construction](README.md#construction), set $L=H\mathbin{\square}K_2$. To retain normalized sign vectors for the labels of $L$, tensor each vector for $H$ with one of two normalized sign vectors having mutual inner product $-\lambda$, according to the layer. Such vectors exist by taking any adjacent pair of the original graph. Thus both kinds of edges have inner product $-\lambda$. Write $u_b$ for the resulting vector at label $b$.

## Pair moments

We adapt [Charikar's construction as detailed by Hatami, Magen and Markakis, Section 4.1](https://www.cs.toronto.edu/~avner/papers/IG-l1.pdf#page=8). Set $h=\lfloor p^{1/8}\rfloor$ and

$$
P(z)=z^{2h}+2h\lambda^{2h-1}z,\qquad
K_{bd}=P(u_b\cdot u_d)/P(1).
$$

The matrix $K$ is a convex combination of Gram matrices of the vectors and their $2h$-fold tensor powers. Both families are normalized sign vectors. Thus $K$ has diagonal one and is an average of matrices $\sigma\sigma^{\mathsf T}$ for sign vectors $\sigma$ indexed by labels. Differentiation shows that $P$ has its minimum at $-\lambda$. Therefore $K_{bd}\ge -\gamma$ with equality for every adjacent pair, where

$$
\gamma=\frac{(2h-1)\lambda^{2h}}{1+2h\lambda^{2h-1}}\longrightarrow1.
$$

Here $h(1-\lambda)\to0$. Set $\beta=\gamma/(1+\gamma)<1/2$.

Prescribe $\mathbb E g_b=\beta$ and pair moments

$$
p_{bd}=\beta^2+\beta(1-\beta)K_{bd}.
$$

The covariance matrix is positive semidefinite by construction. This implies positivity of the full moment matrix after adjoining the constant by writing each affine square expectation as its variance plus its squared mean. The diagonal is $\beta$, and $0\le p_{bd}\le\beta$ since $K_{bd}\ge-\gamma$. Thus every pair has the required Boolean distribution. Adjacent labels have joint omission probability zero.

## Triple distributions

For three distinct labels index the moments by $p_{12},p_{13},p_{23}$. A distribution with these means and pair moments exists if the following interval for the probability $z$ of all three ones is nonempty.

$$
\max\left(0,\max_i(p_{ij}+p_{ik}-\beta)\right)
\le z\le
\min\left(\min_{i<j} p_{ij},1-3\beta+p_{12}+p_{13}+p_{23}\right).
$$

Here $j,k$ are the other two indices. Indeed the pair-only probabilities are $p_{ij}-z$, the singleton probabilities are $\beta-p_{ij}-p_{ik}+z$, and the remaining probability is the last upper bound minus $z$.

Since $K$ is a mixture of sign products, $K_{ij}+K_{ik}-K_{jk}\le1$ and $K_{12}+K_{13}+K_{23}\ge-1$, by inspecting three signs. The first gives $p_{ij}+p_{ik}-\beta\le p_{jk}$. The second gives $1-3\beta+\sum p_{ij}\ge(1-2\beta)^2$. All other comparisons follow from $0\le p_{ij}\le\beta\le1/2$. So the interval is nonempty.

These choices are consistent across all overlaps because the means and pair moments determine the full pair distributions. Every adjacent pair has simultaneous omission probability zero, so every local distribution respects the vertex cover constraints. Pull back these distributions as above.

The objective is $3|M|(1-\beta)$, while $\tau(G)=3|M|(1-\alpha(L)/q)$. The ratio of the two quantities tends to two. The label graph may grow with the requested accuracy. For each chosen accuracy the degree bound and logarithmic locality constant remain uniform as the lift order grows.

## Other relaxations

[Gouveia and Pfeiffer, Theorem 4.4](https://doi.org/10.1016/j.orl.2014.01.003) allow squares of quadratic polynomials for the second theta body. [Benabbas, Chan, Georgiou and Magen, Theorem 1.1](https://doi.org/10.4230/LIPIcs.FSTTCS.2011.41) study vertex cover with consistent distributions through six variables. The [review](review/README.md) compares the hypotheses. The degree-two calculation here does not establish a gap in those stronger systems.
