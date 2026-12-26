# A common obstruction for both parities and all anisotropies

Reviewed reduction for [Cui, Ding and Wu, Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20), [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). 26 December 2026 UTC. See the [review](path-review.md). No Lean or Rocq verification.

We move a product rule from one-sided boundary data to the desired pair of weights. Its nodes solve two polynomial equations. The first polynomial is the maximizing square root. The second is auxiliary. We choose it to keep all common roots away from the four sides. One determinant detects both loss of a positive weight and collision of two nodes. Compactness of the cell lets us work entirely with *real* zeros. We need no test of the leading forms at infinity.

## 1. Statement

Exchange the two axes so that $0\le\theta\le1$. Put $t=(1-\theta)/(1+\theta)$, $n=\lfloor k/2\rfloor\ge1$. Write $I$ for the uniform probability integral on $[-1,1]$, $E$ for the mean of the endpoint values, and $C=I\otimes I$, $X=E\otimes I$, $Y=I\otimes E$. Define

$$
z=\max_{0\ne p\in\mathbb P^n}\frac{(X+tY)(p^2)}{C(p^2)},\qquad
a=1/z,\qquad b=t/z,\qquad L=C-aX-bY .
$$

Normalize the maximizing square root $q$ of parity $n$ in the first coordinate and even in the second by $q(1,1)=1$. The [angular argument](angular.md) gives simplicity **in this block** and $q(x,y)\ne0$ for $|x|\ge1$. Write $B$ for the polynomial constructed in Section 2. Define the divided differences

$$
D_x h=\frac{h(x,y)-h(s,y)}{x-s},\qquad D_y h=\frac{h(s,y)-h(s,r)}{y-r}
$$

and set

$$
W(s,r)=L_{x,y}\big((D_x q)(D_y B)-(D_x B)(D_y q)\big).
$$

The quotients are polynomial divided differences, evaluated by derivatives at equal arguments. All moments used here have degree at most $2n-1$.

**Theorem 1.** If the square conjecture fails at $t_\ast\in(0,1]$, there are $0<t<t_\ast$ and $-1<s,r<1$ with

$$
q(s,r)=B(s,r)=W(s,r)=0 .
$$

All coefficients in this test come from the original square problem and univariate Legendre polynomials. If there are no such triples before $t_\ast$, then for every $0\le t<t_\ast$ there is a positive cubature for $L$ with $n(n+1)$ distinct interior points. At $t_\ast$ the rule may have fewer points. A triple could merely be a defect of this construction, so it would not itself disprove the conjecture.

The [axis obstruction](axis-even/axis.md) shows that such a triple does occur for this auxiliary choice at $n=74$. The statement above is a necessary condition only.

## 2. The auxiliary polynomial

Let $P_j$ denote the Legendre polynomial with $P_j(1)=1$, $D_j=P_{j+1}'$, $c_j=(j+1)(j+2)/2$. Put $D_{-1}=D_{-2}=0$. The identity

$$
D_j=\sum_{0\le l\le j,\thinspace l\equiv j\bmod 2}(2l+1)P_l
$$

gives $D_j(1)=c_j$. Thus $D_j$ reproduces evaluation at 1 under $I$ on its parity through degree $j$. Testing with $D_n(x)$ gives $z\ge c_n+t$. For $\mu_h=I-hE$ put

$$
F_j(h,x)=(1-hc_j)P_j(x)+hD_j(x)
=(1-hc_{j-2})P_j(x)+hD_{j-2}(x).
$$

This polynomial equals 1 at 1 and is orthogonal under $\mu_h$ to all lower degrees by parity and reproduction. Its leading coefficient is nonzero for $j=n,n+1$ and $h\in\lbrace a,b\rbrace$ since $hc_{n-1}<1$.

**Even $n$.** Take

$$
B(x,y)=F_{n+1}(b,y)-y F_n(a,x).
$$

This subtracts a polynomial in $x$ so that $B(1,1)=0$. In fact $B$ vanishes at all four corners. As $L=\mu_a\otimes\mu_b-abE\otimes E$, orthogonality gives $L(Bh)=0$ for every $\deg h\le n-1$. For $|x|<1$, $|F_n(a,x)|<1$ since it is a convex combination of Legendre values including a positive weight on $P_n$ and $|P_j(x)|<1$ there for $j>0$. Thus $B(x,\pm1)\ne0$ for $|x|<1$.

**Odd $n=2m-1$.** Work first at $0\le t<1$. On the block $\mathcal U$ of polynomials of total degree at most $n$, even in $x$ and odd in $y$, let $R$ reproduce evaluation at $(1,1)$ under $\mu_a\otimes\mu_b$. This product form is positive definite on $\mathcal U$. At $t>0$ each one-dimensional factor is positive definite through degree $n$ since $a,b<1/c_n$. At zero we need the first factor only through degree $n-1$. By the [angular result](angular.md), $L$ is strictly positive definite on $\mathcal U$. Testing on $R$ gives $1-abR(1,1)>0$. Take

$$
B(x,y)=(1-abR(1,1)) F_{n+1}(b,y)+ab\thinspace y R(x,y).
$$

Here $B(1,1)=1$. By parity, when checking $L(Bh)=0$ for $\deg h\le n-1$, we need only consider $h$ even in both variables. The first summand vanishes under product integration by orthogonality. The second gives $ab h(1,1)$ by reproduction on $yh\in\mathcal U$, canceling the corner term.

For both parities $L(qh)=0$ when $\deg h\le n$ by the maximizing equation. The polynomials $B,q$ and the moments of $L$ are real analytic in $t$ up to every $t<1$. Indeed the block eigenvalue is simple, so the characteristic equation and a nonzero cofactor give a locally analytic eigenpair. The specified normalization agrees on overlaps. The inverse Gram matrix defining $R$ is analytic by its positive determinant.


## 3. The two remaining sides

**Lemma 2.** For odd $n$, all $0\le t<1$ and $|x|\le1$ we have $B(x,\pm1)\ge1/16$.

The issue is that $R(x,1)$ can have coefficients with different signs when expanded in monomials. We expand in endpoint kernels instead. Write $C_i=c_{2i-1}$, $B_j=c_{2j}$ for the scalars used in the [isotropic calculation](criterion.md). In one parity the endpoint reproducer under $\mu_h$ through degree $l$ is $D_l/(1-hc_l)$. Use successive differences of these reproducers in the odd variable. The product expansion of $R$ then gives

$$
abR(x,1)=\sum_{i=1}^m
\frac{t(4i-1)z B_{m-i}}{(z-t C_i)(z-t C_{i-1})(z-B_{m-i})}
\frac{D_{2(m-i)}(x)}{B_{m-i}} .
$$

Indeed evaluation at 1 of odd increment $i$ gives $(4i-1)/[(1-bC_i)(1-bC_{i-1})]$, leaving first-variable degrees through $2(m-i)$. The term $i=m$ is constant and drops out of $ab(R(1,1)-R(x,1))$. Every other coefficient is bounded by its value at $t=1,z=C_m$, since it increases in $t$ and decreases in $z$ when positive.

The sum of these upper bounds for $1\le i<m$ is below $3/4$. For $m\ge100$ this is exactly the estimate on $\sum_{i<m} r_i(C_m)$ in [Section 2 of the criterion](criterion.md#2-two-scalar-bounds). For $1\le m<100$ use Python 3.10 or newer and run `python3 -B wall.py` with the [exact check](wall.py). It reports the largest rational value $587891845/799959888$ at $m=5$. The bound $D_{2j}(x)\ge-B_j/4$ on this interval follows from the five-vector argument in [Section 3 of the criterion](criterion.md#3-geometry-and-quotient). Therefore

$$
B(x,\pm1)=1-ab(R(1,1)-R(x,1))\ge1-\frac54\frac34=\frac1{16}.
$$

## 4. Continuation of the nodes and weights

**Lemma 3.** Suppose $L$ has a rule exact through degree $2n$, supported on distinct common zeros of $q,B$. At any such zero $P$ with weight $w_P$,

$$
W(P)=w_P J(P),\qquad J=q_x B_y-q_y B_x .
$$

In fact at any two *different* common zeros the matrix with rows $(D_x q,D_y q)$ and $(D_x B,D_y B)$ kills the nonzero column $(x-s,y-r)$ by telescoping. At equal points its determinant is precisely $J$. Integrating proves the formula. At any other common zero $P$, the same proof gives $W(P)=0$.

**Proof of Theorem 1.** At $t=0$ the maximizer is $q=D_n/c_n$ by the univariate reproducing identity and the bound $c_n$ on endpoint evaluation in each parity. At its zeros $B=P_{n+1}(y)$ for both parities. The Cartesian product of the $n$ zeros of $D_n$ and the $n+1$ zeros of $P_{n+1}$ gives simple interior common zeros. The $(n+1)$-point Gauss rule for $I_y$ is exact through $2n+1$. The interior weights of the $(n+2)$-point Gauss–Lobatto rule for $I_x$ represent $\mu_a$ through that degree because the total endpoint weight equals $1/c_n$. All these weights are strictly positive. See also [the Lobatto calculation](../strip.md).


For clarity, exactness of the initial rule alone would not guarantee exactness after moving its nodes. The following interpolation argument gives this implication locally. The subspaces $q\mathbb P^n$ and $B\mathbb P^{n-1}$ are independent at $t=0$. Indeed $q$ and $B$ are coprime there by their restrictions to the vertical lines $D_n(x)=0$, and a multiplier of $q$ has degree below $\deg B$. These spaces remain independent for small $t$ by continuity of a nonzero minor. Both are annihilated by $L$. Their codimension together in $\mathbb P^{2n}$ equals

$$
\binom{2n+2}{2}-\binom{n+2}{2}-\binom{n+1}{2}=n(n+1).
$$

Continue the simple zeros by the real analytic implicit function theorem. Their evaluations are independent by the very determinants in Lemma 3, which give cardinal polynomials after division by $J(P)$. Thus they span the dual of the indicated quotient near zero. The resulting rule has weights $W(P)/J(P)$.

Continue along the interval as long as the $n(n+1)$ labeled points remain distinct, simple and interior and the weights remain positive. Along any such continuation the moment identities persist. Indeed both sides of each identity are real analytic functions of $t$ agreeing on an initial interval. This step avoids any assumption about complex intersections at infinity.

Suppose there is no triple as in Theorem 1. If the continuation stops at some $T<t_\ast$, take a sequence of parameters increasing to $T$. Each weight is bounded by $L(1)\le1$. By compactness a subsequence of the labeled points and weights converges. All limit points are common zeros, and all are interior by the angular argument, Section 2 and Lemma 2. The identity $W=w_P J$ passes to each labeled limit, even if two labels now coincide. Since $W$ cannot vanish there, each limiting weight is positive and each limiting point simple. Two labels cannot coincide, since the implicit function theorem would make them the same root for all sufficiently close parameters in the subsequence. Apply that theorem at all limiting points. The resulting branches agree with the earlier ones near a sufficiently late parameter of the subsequence by local uniqueness, extending the rule beyond $T$. This is a contradiction.

A final subsequence as $t$ increases to $t_\ast$ yields a nonnegative representing rule through degree $2n$ by continuity of the largest eigenvalue and all moments, even when $t_\ast=1$. At odd total degree $2n+1$, use reflection averaging, which lowers the test degree to $2n$ and preserves nonnegativity. The rules before $t_\ast$ are themselves reflection invariant by uniqueness near zero and analytic continuation, so their limits have the same property. Thus $L(p)\ge0$ for all the required nonnegative tests. A square realizes equality, proving Theorem 1.
