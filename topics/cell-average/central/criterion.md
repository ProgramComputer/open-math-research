# The odd half-degree isotropic problem is a single explicit Hankel matrix test

Reviewed reduction for Cui, Ding and Wu's [Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20), issue 726. The exact test proves twelve additional degree cases at equal directional weights. It does **not** establish positivity of the matrix in general.

Let $n=\lfloor k/2\rfloor=2m-1$ and $\theta=0$. Use $I$ for uniform probability integration on $[-1,1]$, $E$ for the mean of endpoint values and $L=I\otimes I-(E\otimes I+I\otimes E)/\lambda$. We construct $\lambda$ and a polynomial $Q(x,y)$ of degree $n$, odd in $x$ and even in $y$. Put $Q^\ast(x,y)=Q(y,x)$. The following hold for every $m\ge1$.

1. The best square ratio is $1/\lambda$. Both $Q$ and $Q^\ast$ attain it, and $L$ kills their multiples through total degree $2n$.
2. The leading coefficient of $x^n$ in $Q$ strictly exceeds the sum of the absolute values of all other coefficients of degree $n$. Consequently the two curves have no common point at infinity. Their quotient algebra has dimension $n^2$, with basis $x^i y^j$ for $0\le i,j<n$.
3. Every *real* common zero is strictly inside the cell. In fact $Q(x,y)>0$ for all $x\ge1$ and all real $y$.
4. There is a unique functional $T$ on the quotient algebra agreeing with $L$ up to total degree $2n$. Conjecture 3.2 for this $(k,\theta)$ holds if and only if the single matrix $H_{ij,ab}=T(x^{i+a}y^{j+b})$ in that basis is positive semidefinite. No tests for support, simple zeros, or nonsingularity of the quotient form are needed. If the conjecture holds, the representing measure of $L$ on the cell through degree $2n$ is unique.
5. Exact interval arithmetic proves positive definiteness for $n=5,7,9,11,13,15$. Thus the conjecture holds at $\theta=0$ for $k\in\lbrace 10,11,14,15,18,19,22,23,26,27,30,31\rbrace$. In each case the unique residual rule has exactly $n^2$ positive nodes.

The [angular argument](angular.md) gives another proof of the exterior bound and identifies the optimal parity even at nonzero anisotropy. The proof here is independent.

## 1. Constructing the kernel

Let $P_l$ be the Legendre polynomial with $P_l(1)=1$. Set $D_l=P_{l+1}'=\sum_{r\le l,\thinspace r\equiv l\bmod2}(2r+1)P_r$ and $D_{-1}=0$. Write $C_i=D_{2i-1}(1)=i(2i+1)$ and $B_j=D_{2j}(1)=(j+1)(2j+1)$. For $z>C_m$ let $\mu=I-E/z$. On one parity of the univariate space of degrees through $n$, $E$ on products is the rank-one form $f(1)g(1)$. The reproducing kernel of evaluation at $1$ in parity $l\bmod 2$ through degree $l$ with inner product $\mu(fg)$ is

$$
U_l=\frac{D_l}{1-D_l(1)/z}.
$$

Indeed $D_l$ reproduces evaluation for $I$, so substitution proves the formula. The inner product is positive definite by Cauchy–Schwarz and $D_l(1)\le C_m$. Put $U_{-1}=0$.

On the odd-even block of total degree at most $n$, the reproducing kernel for evaluation at $(1,1)$ under $\mu\otimes\mu$ is

$$
Q_z(x,y)=\sum_{i=1}^m [U_{2i-1}(x)-U_{2i-3}(x)] U_{2(m-i)}(y).
$$

The successive differences are the kernels of the orthogonal increments in the first variable. On products in this block $I\otimes I-(E\otimes I+I\otimes E)/z$ differs from $\mu\otimes\mu$ by subtracting $z^{-2}$ times the rank-one evaluation form at $(1,1)$. It is positive semidefinite with nontrivial kernel exactly when $Q_z(1,1)/z^2=1$, namely

$$
\sum_{i=1}^m r_i(z)=1,\qquad r_i(z)=\frac{(4i-1)zB_{m-i}}{(z-C_i)(z-C_{i-1})(z-B_{m-i})}.
$$

Each term is strictly decreasing for $z>C_m$. The sum goes from infinity to zero. Define $\lambda$ as its unique solution and write $Q=Q_\lambda$.

The even-odd block follows by exchange. In the orthonormal product Legendre basis the boundary matrix has nonnegative entries. Its row $(i,j)$, column $(u,v)$ entry is

$$
\mathbf1_{j=v}\sqrt{(2i+1)(2u+1)}+\mathbf1_{i=u}\sqrt{(2j+1)(2v+1)}
$$

within a parity block. Each of the other blocks has total degree at most $n-1$. Shift the first index of the even-even block up by one and the second of the odd-odd block up by one. This embeds each into the odd-even block with all entries at least as large. Taking componentwise absolute values in the Rayleigh quotient proves the desired bound there also. Different parity blocks are orthogonal for both forms. This proves assertion 1.

## 2. Two scalar bounds

**Correction, 26 December 2026.** The first draft omitted a factor $1/m$ from the upper bound just before the estimates of $T_0$ and $T_1$. That weaker bound did not imply the claimed estimate on $S$. The [independent reviewer](review.md) identified the omission and supplied the intermediate inequality below. The finite checks use the original expression for $S$ and are unchanged.

Let $\delta=\lambda-C_m$, $L_i=4^{-i}\binom{4i}{2i}$, the leading coefficient of $P_{2i}$. With $j=m-i$ the leading coefficient of $x^{2i-1}y^{2j}$ in $Q$ is

$$
\frac{2iL_i(4j+1)L_j\lambda^2}{(\lambda-C_i)(\lambda-B_j)}.
$$

This follows from $D_{2i-1}=P_{2i}'$ and the expansion of $D_{2j}$. In particular the ratio of all other leading coefficients to the pure coefficient is

$$
S(\lambda)=\sum_{i=1}^{m-1}
\frac{i L_i L_j(4j+1)(\lambda-C_m)(\lambda-1)}
{m L_m(\lambda-C_i)(\lambda-B_j)}.
$$

It increases with $\lambda$. Indeed the logarithmic derivative of each nonzero term is the sum of a positive and a negative difference of reciprocals. We have $C_m-C_i=j(2m+2i+1)\ge B_j-1$ and $(\lambda-C_m)(\lambda-C_i)\le(\lambda-B_j)(\lambda-1)$.

We show $S(\lambda)<1$ and $r_m(\lambda)>1/5$. For $1\le m<100$, run `python3 infinity.py` from the directory containing the [finite check](infinity.py) (Python 3.10 or newer, standard library). The script finds an upper bound $z=C_m+d/10$ with $10\le d\le40$ by the decreasing equation. It checks $S(z)<1$ and $(4m-1)/[(z-C_m)(z-C_{m-1})]>1/5$ using exact fractions. The largest $S(z)$ from those checks occurs at $m=8,d=28$ and is below $0.893$.

For $m\ge100$, first show $\delta<4$. At $z=C_m+4$, the last term $r_m(z)$ is less than $1/4$ by substitution. The other terms are bounded above by their values at $C_m$. For $j=m-i\ge1$ these are

$$
r_i(C_m)=\frac{(4i-1)(2j+1)m(2m+1)}
{(2i-1)j[4(m+i)^2-1] (2m-i+1)}.
$$

Write $f(u)=2/[(1+u)^2(2-u)]$. The right side is at most

$$
\frac{f(i/m)}{m(1-1/(2m))}\left(1+\frac1{2i}\right)\left(1+\frac1{2j}\right).
$$

Use $1/(4i-2)\le 1/(2i)$ and $(1+1/(2m))/(1-1/(4m^2))=1/(1-1/(2m))$. The function $f$ decreases on $[0,1]$, with $f(0)=1$ and integral $1/3+(4/9)\log 2<0.65$. Since $1/(ij)=(1/i+1/j)/m$, the sum over $1\le i<m$ is less than

$$
\frac{0.65+(1+1/(2m))(1+\log m)/m}{1-1/(2m)}<\frac34.
$$

This proves $\delta<4$, hence $r_m(\lambda)>(4m-1)/[4(4m+3)]>1/5$.

By induction on $h\ge1$, $1/(2\sqrt h)\le4^{-h}\binom{2h}h\le1/\sqrt{3h+1}$. Thus $L_i L_j/L_m\le\sqrt{2m}/(3\sqrt{ij})<\sqrt m/(2\sqrt{ij})$. Also

$$
\frac{i(4j+1)(\lambda-1)}{m(\lambda-C_i)(\lambda-B_j)}
\le \frac{4mi(1+1/(2m))(1+1/(4j))}{(2i-1)(m+i)(2m-i)}
\le \frac1m\left(1+\frac1{2m}\right)\left(1+\frac1i\right)\left(1+\frac1{4j}\right).
$$

For the first inequality replace $(\lambda-1)/[(\lambda-C_i)(\lambda-B_j)]$ by its larger value at $C_m$. Use $C_m-C_i=j(2m+2i+1)$, $C_m-B_j=(2i-1)(2m-i+1)$ and $C_m-1<2m^2(1+1/(2m))$. The second inequality follows from $(m+i)(2m-i)\ge2m^2$ and $2i/(2i-1)\le1+1/i$.

Put $T_0=\sum 1/\sqrt{ij}$ and $T_1=\sum 1/(i\sqrt{ij})$ over the same range. Convexity of $1/\sqrt{x(m-x)}$ bounds $T_0$ by its integral $\pi$ using the unit intervals centered at the integers. Splitting $T_1$ at $m/2$ gives $T_1\le 3\sqrt{2/m}+2\pi/m$, since $\sum_{h\ge1}h^{-3/2}\le3$. Therefore

$$
S(\lambda)\le \frac{2}{\sqrt m}\left(1+\frac1{2m}\right)
\left[T_0+\left(\frac54+\frac1{2m}\right)T_1\right]<1.
$$

The factor $2/\sqrt m$ comes from $\delta<4$, $\sqrt m/2$ in the binomial estimate and $1/m$ in the preceding bound. The resulting majorant decreases with $m$ and is below $0.755$ at $m=100$.

## 3. Geometry and quotient

Normalize $Q$ so its pure coefficient is one. At any complex point with $|x|\ge|y|$ and $x\ne0$ its leading homogeneous form is nonzero by strict dominance. The exchanged statement holds for $Q^\ast$. Thus there is no common zero at infinity.

For the basis claim, in each degree $h\ge n$ eliminate every monomial $x^i y^j$ with $i\ge n$ by the corresponding multiple of $Q$, then those with $i<n$ and $j\ge n$ by the multiples of $Q^\ast$. More precisely use these equations simultaneously. Their matrix on the monomials to eliminate has diagonal one and sum of absolute off-diagonal entries at most $S(\lambda)<1$. It is invertible by considering the largest component of any putative null vector. Iterate in descending degree. No extra relation appears. To see this, if a combination $AQ+BQ^\ast$ exhibits cancellation of its highest degree, coprimality of the leading forms makes the top terms of $A,B$ a common polynomial times the leading forms of $Q^\ast,-Q$, respectively. Subtract that polynomial times $(Q^\ast,-Q)$ to lower the degree. Hence all relations through degree $h$ use multipliers of degree at most $h-n$. The kernel of this combination map consists of polynomial multiples of $(Q^\ast,-Q)$ of multiplier degree through $h-2n$, since $Q,Q^\ast$ are coprime. Counting dimensions gives precisely the number of monomials of degree at most $h$ with both indices below $n$ by inclusion-exclusion. This proves assertion 2.

For assertion 3 use the unscaled $Q$. We need $D_{2j}(y)\ge -B_j/4$ for $|y|\le1$. Here is a proof. The generating function of $D_l(s)$ is $(1-2st+t^2)^{-3/2}$, by differentiating the Legendre generating function in $s$. For each unit vector $v$ in $\mathbb R^5$, $Z_v(X)=|X|^l D_l(v\cdot X/|X|)$ is a harmonic polynomial. Indeed these are the homogeneous terms in $|v-X|^{-3}$, harmonic near zero. The inner product of $Z_u,Z_v$ on the unit sphere is a positive constant times $D_l(u\cdot v)$. To verify this, extend the expression homogeneously in $u$. It is harmonic by the same formula, and invariant under rotations fixing $v$. Such homogeneous harmonic polynomials form a one-dimensional space, since in coordinates along $v$ the coefficients of $s^{l-2a}|X_\perp|^{2a}$ are fixed successively by the vanishing Laplacian. The constant is positive by taking $u=v$. Consequently $D_l(u\cdot v)$ is a positive semidefinite kernel. For $0\le y\le1$ take five unit vectors in $\mathbb R^5$ with all off-diagonal inner products $y$ (their Gram matrix is positive semidefinite). Test the kernel on the vector of ones and apply evenness for $y<0$.

For $x\ge1$ the numbers $P_l(x)$ are positive and nondecreasing in $l$, by the three-term recurrence. Each normalized difference

$$
A_i(x)=\frac{U_{2i-1}(x)-U_{2i-3}(x)}{U_{2i-1}(1)-U_{2i-3}(1)}
=(1-C_{i-1}/\lambda)P_{2i-1}(x)+D_{2i-3}(x)/\lambda
$$

is a convex combination of the values of odd $P_l(x)$, and increases weakly with $i$. Passing from $i$ to $i+1$ shifts a nonnegative part of the weight from $P_{2i-1}$ to $P_{2i+1}$. Thus for $|y|\le1$,

$$
Q(x,y)/\lambda^2=\sum_i r_i(\lambda) A_i(x)\frac{D_{2(m-i)}(y)}{B_{m-i}}
\ge A_m(x)\left[r_m(\lambda)-\tfrac14(1-r_m(\lambda))\right]>0.
$$

For $|y|>1$ every term is positive by parity and the Legendre expansion. Oddness and exchange prove the strict support bound.

## 4. A complete test at each fixed odd half degree

Define $T$ by using $L$ on the basis. The descending elimination above preserves $L$ on degrees up to $2n$ because it uses only annihilated multiples. The basis has degrees through $2n-2$, giving uniqueness. The entries of $H$ are obtained by the same elimination on monomials through degree $4n-4$.

If Conjecture 3.2 holds, $L$ is positive on the polynomials nonnegative on the square in the stated degree range. In finite dimension a positive representing measure exists. Indeed normalize by $L(1)>0$ and use separation from the compact convex hull of the point evaluations, whose separating affine functional would give a nonnegative polynomial contradicting positivity. Every such measure is supported on the common zeros by testing $Q^2$ and $(Q^\ast)^2$. It therefore equals $T$ on the quotient, so $H$ is positive semidefinite. Any two measures coincide because polynomials interpolate arbitrary values on a finite set of distinct real points. Finiteness follows already from the finite dimension of the quotient.

Conversely if $H$ is positive semidefinite, the radical of the bilinear form $T(fg)$ is an ideal, since $T((xf)g)=T(f(xg))$ and likewise for $y$. On the quotient by this radical the commuting multiplication operators are self-adjoint for a positive definite inner product. Diagonalize them simultaneously. Every joint eigenpair is a common real zero of $Q,Q^\ast$ and hence interior. Squared norms of the projections of the constant vector give nonnegative weights representing $T$ on all polynomials, thus $L$ through degree $2n$. If $k=2n+1$, reflection symmetry gives the same result through $k$, since the extra monomials have at least one odd exponent. This proves assertion 4.

## 5. Exact checks of the quotient form

With Python 3.10 or newer and assertions enabled, place [the interval checker](quotient.py) and [the finite scalar check](infinity.py) in the same directory. Run

~~~sh
python3 -B infinity.py
python3 -B quotient.py
~~~

The second command prints six lines beginning with `PASS`, for $n=5,7,9,11,13,15$. These degrees give 25, 49, 81, 121, 169 and 225 strictly positive pivots respectively.

Here is how to audit the interval argument. The checker uses integer endpoints in units of $2^{-512}$. Multiplication rounds the minimum of the four endpoint products down and the maximum up. For division it first checks that the interval for the divisor is strictly positive, then reciprocates the endpoints in reverse order, rounding outwards. All operations therefore enclose their exact results. The scalar equation for $\lambda$ is bracketed by exact rational inequalities between adjacent grid points. The checker constructs $Q/\lambda^2$ using

$$
D_l(x)=\sum_{a=0}^{\lfloor l/2\rfloor}
\frac{(-1)^a(2l+2-2a)!}{2^{l+1}a!(l+1-a)!(l-2a)!}x^{l-2a},
$$

which follows by differentiating Rodrigues' formula for $P_{l+1}$. The empty sum gives $D_{-1}=0$.

Reflection invariance of the ideal and the basis functional kills all moments with an odd exponent. For even $a,b$ and $a+b\le2n$ the starting moments are $(\lambda-2-a-b)/[\lambda(a+1)(b+1)]$. For each higher even total degree in turn, the checker solves the simultaneous equations of Section 3 restricted to even exponents. Positive lower endpoints for all pivots justify elimination without row exchanges, and back substitution encloses each new moment. Finally it builds all four parity blocks of $H$ from those intervals. Positive lower endpoints for every pivot in elimination imply positive definiteness of each exact symmetric block by the successive Schur complement criterion.

When $H$ is positive definite, the representation in Section 4 acts on the entire $n^2$-dimensional quotient. The constant vector is cyclic under the two multiplication operators because every class is a polynomial applied to it. Thus each joint eigenspace is one-dimensional and has nonzero projection of the constant. This gives exactly $n^2$ distinct real interior nodes, all with strictly positive weights, proving assertion 5.

What remains open is to prove $H\succeq0$ for all $m$, or to certify a failure for one $m$. The structural bounds alone do not prove this last inequality.
