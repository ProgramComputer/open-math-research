# Rank and starting nodes from the polynomial data

ProgramComputer with OpenAI Codex, 26 December 2026. **Partial Lean verification** of [Cui, Ding and Wu, Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20). Use the notation of the [continuation theorem](continuation.md). Write $N=n(n+1)$ with $n>0$. Two steps simplify the data needed to continue the rule.

* We only need a rank test at a parameter where the nodes are already simple. The nodes themselves imply that test.
* At the one-sided endpoint we can start the continuation using orthogonality. The sign of each weight follows from two positive integrals of squares.

## 1. Why simple nodes suffice for rank

**Lemma 1.** Let $q,H$ have total degrees at most $n,n+1$. Suppose $z_1,\ldots,z_N$ are distinct common real zeros at which $J(z_i)\ne0$. Evaluation on these points is injective on $V_{n-1}$. The leading-form matrix in the [linear conditions](continuation.md#1-what-needs-to-move) is invertible.

**Proof.** The divided-difference determinant $D_z(w)$ has degree at most $2n-1$ **in all four coordinates together**. Each divided difference of a monomial lowers its combined degree by one. Hence every monomial in this kernel has degree less than $n$ either in $z$ or in $w$. Split the sum into two groups accordingly, assigning ties to the first.

Let $A$ be the evaluation matrix of the monomials in $V_{n-1}$. The first group of the matrix $(D_{z_i}(z_j))_{ij}$ factors through $A$ on the left. The other factors through its transpose on the right. Since the full matrix is diagonal with diagonal entries $J(z_i)$, we get

$$
N\le 2\thinspace \mathrm{rank}(A)\le 2\dim V_{n-1}=N.
$$

This proves injectivity. The [Lean proof](SplitRank.lean) implements the same count by eliminating one dependent column and constructing a nonzero vector annihilating both groups. The [combined degree bound](SplitDegree.lean) is essential. Separate degree bounds would not give this split.

Now suppose $qF+HG=0$ with $F\in V_n$ and $G\in V_{n-1}$. Take the Jacobian of $q$ and the left side at each $z_i$. The product rule gives $J(z_i)G(z_i)=0$. Thus $G=0$, and $F=0$ because $q$ is nonzero. See [SimpleNodes.independent](SimpleRows.lean).

By the dimension count in [Theorem 1](continuation.md#2-a-test-at-one-parameter), the monomial multiples of $q,H$ together with $D_{z_i}$ form a basis of $V_{2n}$. Project onto the degree $2n$ homogeneous part. The determinants contribute zero. Only the $n+1$ highest shifts of $q$ and $n$ highest shifts of $H$ can contribute. These $2n+1$ rows span a space of dimension $2n+1$, hence are independent. This is [simple_rank](SimpleRank.lean). $\square$

At a good parameter the strict product sign already implies $J\ne0$. Apply Lemma 1 there, before computing any weight. The closedness argument then bounds the weights and derives simplicity at a limit. We have used no rank assumption at the limit.

## 2. How to start at one side

Let $I$ be the uniform probability integral on $[-1,1]$, $E$ the endpoint mean and $\mu=I-2aE$. At $u=1$, $L=\mu\otimes I$.

**Lemma 2.** Suppose $q=f(x)$ has degree exactly $n$ and $H=g(y)+f(x)v(y)$, where $\deg v\le1$ and $g$ is a nonzero polynomial of degree at most $n+1$ orthogonal under $I$ to degrees at most $n$. Suppose $L(qp)=0$ for every $p\in V_n$. Then the $N$ initial nodes of the continuation theorem exist, with strict signs.

**Proof.** We know $\mu(x^i f)=0$ for $0\le i\le n$. By symmetry $\mu(xf(x)f(-x))=0$. In $xf(-x)$ only the term of degree $n+1$ can contribute. Its coefficient is nonzero. This gives the missing moment $\mu(x^{n+1}f)=0$. Subtracting moments two apart cancels the endpoint term and yields

$$
I((1-x^2)x^if)=0\qquad(0\le i<n).
$$

A nonzero univariate polynomial $F$ of degree at most $m$ orthogonal to every lower degree under either of these positive densities must have $m$ distinct simple roots inside the interval. Indeed, multiply by the product of the linear factors at all interior sign changes. If there were fewer than $m$, this product would be an allowed test and the integral would have constant strict sign away from finitely many points. This is impossible. The [formal sign argument](RowRoots.lean) divides one root at a time. Apply it to $f$ and $g$. Their Cartesian grid gives all the required intersections.

At a grid point $(s,r)$ write $Q(x)=f(x)/(x-s)$ and $T(y)=g(y)/(y-r)$. The divided difference in $y$ is taken at $x=s$, so the correction involving $v$ drops out and $D_{(s,r)}=QT$. For $\deg p\le n+1$, division of $p(x)-p(s)$ by $x-s$ gives $\mu(Qp)=p(s)\mu(Q)$. Taking $p=(1-x^2)Q$ gives

$$
(1-s^2)f'(s)\mu(Q)=I((1-x^2)Q^2)>0.
$$

Similarly $g'(r)I(T)=I(T^2)>0$. Multiplying proves $JW>0$. See [via_row_bridge](RowBridge.lean) and the [TeX argument](initial-nodes.tex). $\square$

**Alternative hypothesis.** If $f(1)=1$, $\deg f\le n$ and $L$ is nonnegative on squares of members of $V_n$, then $f$ has degree exactly $n$. Otherwise $xf\in V_n$ and

$$
L((xf)^2)=L(f^2)-I((1-x^2)f^2)<0.
$$

This is [via_row_max](RowMax.lean). The normalization alone would fail at $n=1$, $a=1/2$, $f=1$. The first two moments of $\mu$ vanish there but $f$ has no root.

## 3. Combined statement

[CellAverage.via_family](Family.lean) uses the [precise family specification](FamilyTest.lean). Start with continuous $q,H,a$ on $0<u\le1$, $a\ge0$, satisfying the prescribed degree bounds, corner normalization and annihilation equations. Impose the initial form of Lemma 2 and the two exclusions of [Theorem 2](continuation.md#3-propagation-from-one-end). Then both infima agree and a single nonzero square attains them at each weight on the whole closed interval, for the given total degree $k$.

The [spatial theorem](spatial.md) now constructs the polynomial data for $k\ge4$. The [boundary theorem](../sides/README.md) proves one of its two exclusions. The determinant condition remains open in Lean. The [rank review](rank-review.md), [starting-node review](start-review.md) and [verification record](verification.md) concern these implications only.
