# How simple nodes give the cell-average bound

ProgramComputer with OpenAI Codex, 26 December 2026. The two implications below are [checked in Lean](verification.md). They are steps toward [Cui, Ding and Wu’s Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20). Both have hypotheses about the input polynomials. Neither asserts that such polynomials exist for arbitrary degrees.

## 1. What needs to move?

A sharp inequality on the square would follow from a positive rule integrating the difference between the area and a multiple of the boundary average. One can try to place its nodes at the intersections of two curves. A first difficulty is to prove exact integration. A second is to prevent the nodes from colliding, leaving the square or losing positivity as the boundary weights vary. We address the first by polynomial interpolation and the second by bounding each weight by the total mass.

Use the [area and trace averages](README.md#what-the-formal-theorem-asks-for) $C,X,Y$ and put

$$
B_u=(1+u)X+(1-u)Y,\qquad L=C-aB_u.
$$

Write $k$ for the total degree, $n=\lfloor k/2\rfloor>0$ and $V_j$ for the bivariate real polynomials of total degree at most $j$. The second polynomial below is called $H$ here and `b` in Lean. At a parameter $u$ we use the following linear conditions.

* $q\in V_n$, $H\in V_{n+1}$ and $q(1,1)=1$.
* $L(qf)=0$ for all $f\in V_n$, and $L(Hg)=0$ for all $g\in V_{n-1}$.
* Write $q_n,H_{n+1}$ for the top homogeneous parts. The $2n+1$ rows $x^iy^{n-i}q_n$ for $0\le i\le n$ and $x^iy^{n-1-i}H_{n+1}$ for $0\le i<n$ are linearly independent in degree $2n$. This is [RegularTop](NodeTest.lean).

At a point $z=(s,r)$ set

$$
d_x f=\frac{f(x,y)-f(s,y)}{x-s},\qquad
d_y f=\frac{f(s,y)-f(s,r)}{y-r}.
$$

Use polynomial division, including at the removable singularities. Define

$$
D_z=(d_xq)(d_yH)-(d_xH)(d_yq),\qquad
J(z)=D_z(z),\qquad W(z)=L(D_z).
$$

Here $J$ is the Jacobian determinant of $(q,H)$. At any other common zero the determinant vanishes. At the point itself the test for simplicity is $J(z)\ne0$.

## 2. A test at one parameter

**Theorem 1 (intersections).** Suppose the linear conditions hold and there are $n(n+1)$ distinct common zeros $z_i$ in the closed square with $J(z_i)\ne0$ and $W(z_i)/J(z_i)\ge0$. Then for $p\in V_{2n}$,

$$
L(p)=\sum_i\frac{W(z_i)}{J(z_i)}p(z_i).
$$

Consequently, if the test succeeds at each $0<u<1$ for some choice of data at that parameter, the [original infima coincide and have a common nonzero square minimizer](OriginalOCAD.lean) at every $-1\le\theta\le1$ for degree $k$.

**Proof.** The polynomial $D_z$ has degree at most $2n-1$. For each of $f=q,H$,

$$
(x-s)d_x f+(y-r)d_y f=f(x,y)-f(s,r).
$$

At a second, distinct common zero the matrix of the two rows of divided differences thus has a nonzero null vector. Its determinant vanishes there. At $z$ the two rows are the gradients. These [determinant identities](NodeDet.lean) show that the polynomials $D_{z_i}/J(z_i)$ have the identity evaluation matrix on our nodes.

All the monomial multiples $qf,Hg$ in the linear conditions vanish at these nodes. They are linearly independent. Indeed, in a nontrivial relation take the terms of largest nominal degree $j$, counting the two generator degrees as $n,n+1$. Their degree $j$ parts sum to zero. Multiplication by $y^{2n-j}$ would give a nontrivial relation among distinct indexed rows of the top test. See the [degree argument](Lead.lean) and [rank transfer](Sylvester.lean).

Together these multiples and the normalized determinants form a basis, since they are independent and

$$
\binom{n+2}{2}+\binom{n+1}{2}+n(n+1)=\binom{2n+2}{2}.
$$

Apply $L$ to this basis. The multiples vanish and the other values give exactly the displayed weights. The [Lean proof](CardinalRule.lean) implements this argument on monomials. In particular $L(q^2)=0$, so this gives the saturating square and the rule required by the [open-weight reduction](README.md). See [Intersection.rule and via_intersections](Intersections.lean). $\square$

## 3. Propagation from one end

**Theorem 2 (continuation).** Suppose $a,q,H$ depend continuously on $0<u\le1$ in their coefficients, $a\ge0$, and the degree, corner and annihilation conditions hold throughout. The leading-form rank condition is unnecessary. Assume the following two tests.

1. At $u=1$ there are $n(n+1)$ distinct common zeros in the open square with $J(z)W(z)>0$.
2. For each $0<u<1$, every common zero in the closed square is interior and satisfies $W(z)\ne0$.

Then the configuration in test 1 exists throughout $0<u\le1$. In particular the conclusion of Theorem 1 holds at all weights. The second test requires no separate lower bound on the Jacobian.

**Proof.** Call a parameter good if the configuration in test 1 exists there. We prove that the good parameters are relatively open and closed.

**Openness.** At a good parameter $u$ the derivative matrix $A$ of $F_u=(q_u,H_u)$ at a chosen node $z$ is invertible. For nearby $v$ the map

$$
p\longmapsto p-A^{-1}F_v(p)
$$

is a contraction on a sufficiently small closed ball about $z$. Indeed its derivative vanishes at the limiting center. The entries of the difference matrix for two points in the small square tend to zero as both points tend to $z$ and $v\to u$, by polynomial divided differences. Use the distance $|\Delta x|+|\Delta y|$ and bound the change in each coordinate by one quarter of this distance. This gives a common Lipschitz bound $1/2$. Continuity at the center bounds its displacement by half the radius, so the map preserves the ball. Its fixed point is a common zero. This is the [local persistence lemma](LocalNode.lean). Choose disjoint neighborhoods inside the open square, small enough to preserve the strict signs. The [simultaneous choice](OpenNodes.lean) uses only finitely many labels and pairs of labels.

**Closedness.** Let good parameters tend to $u>0$. At $u=1$ use test 1 directly. Otherwise take a common subsequence so all the labeled points converge in the closed square. The limit points are common zeros and hence interior by test 2. At a good parameter [Lemma 1](start-rank.md#1-why-simple-nodes-suffice-for-rank) supplies the leading-form rank condition from the simple nodes alone. Theorem 1 then gives nonnegative weights summing to $L(1)=1-2a\le1$. Thus at each labeled point

$$
|W(z_i)|\le |J(z_i)|.
$$

The [bound](NodeWeight.lean) passes to the limit. Since $W$ cannot vanish there, neither can $J$. The limiting product $JW$ is therefore strictly positive. If two different labels converged to the same point $z$, the off-diagonal identity $D_{z_i}(z_j)=0$ would yield $J(z)=0$. This proves [closedness without loss of nodes](CloseAll.lean).

On each interval $[u,1]$ a nonempty relatively open and closed set containing 1 is the entire interval. The [formal argument](Connected.lean) uses an infimum. Now apply Theorem 1. See [NodePath.continues and via_path](ContinueRule.lean). $\square$

## 4. What is left

The [path specification](PathTest.lean) uses the original positive directional parameter $u$. In the [research argument](../assembly/README.md), $t=(1-u)/(1+u)$ starts at zero and $a=1/((1+u)z(t))$ where $z(t)$ is the optimum trace-to-area quotient on squares. Continuity at $u=0$ is unnecessary. The previous reduction treats this endpoint by a limit of normalized squares.

One still has to construct the continuous family with the stated normalization, degree and annihilation conditions and prove the two exclusions. The [combined theorem](start-rank.md#3-combined-statement) accepts the initial polynomial forms and one-dimensional orthogonality in place of the starting nodes. The separate [layer approach](../layers/README.md) still uses a rank test without knowing the nodes. The [arithmetic and analytic exclusion arguments](../assembly/audit.md) remain outside these Lean theorems. The small-order construction in squared coordinates can instead enter at the [original rule test](OpenTest.lean).
