# A degree recurrence for the cell-average problem

Proposed algebraic reduction for issue 726. This is a research note. It assumes the angular optimizer theorem and, for the odd auxiliary polynomial, the scalar bound from Section 3 of the continuation note. The recurrence itself uses no numerical estimates. The uniform positivity assertion in Section 6 remains open.

## 1. What to check

We use the notation in `central/path.md` and `central/bend/bend.md`. Let $n\ge 2$, $0<t<1$, let $z$ be the optimum on squares for $X+tY$, and set $a=1/z$, $b=t/z$. Thus

$$
L=I\otimes I-a E\otimes I-b I\otimes E
=\mu_a\otimes\mu_b-ab E\otimes E,\qquad \mu_h=I-hE .
$$

The top square root $q$ has degree $n$, parity $n$ in $x$ and even parity in $y$. Normalize $q(1,1)=1$. Write $B$ for the auxiliary polynomial of degree $n+1$. For odd $n$ take the one from `central/path.md`. For even $n$ one may take $B_e$ from `central/bend/bend.md` with any $0\le e<1$ and $n\ge4$. The unmodified case $e=0$ also works at $n=2$. We only assert a sufficient test for fixed data. A choice of $e$ can fail the test.

The moments of $L$ on polynomials of degree at most $2n$ kill $q f$ and $B g$ for $\deg f\le n$ and $\deg g\le n-1$. Also $L$ is positive on squares through degree $n$, with kernel exactly the span of $q$. These follow from the angular and auxiliary results. At $t=1$ with odd $n$ instead take $B=q(y,x)$, of degree $n$. The square kernel is then spanned by $q,B$ and the moments kill both rows with multipliers through degree $n$. For even $n$ one can also run the degree $n+1$ test at $t=1$.

Let $d_B=\deg B$ and $r=n+d_B-2$. In any degree $d$ the monomials are ordered by increasing $x$-exponent, starting with $y^d$. Use $q_n,B_{d_B}$ for the highest homogeneous parts. Find a nonzero row $h=(h_0,\ldots,h_r)$ vanishing on $q_n$ times every homogeneous polynomial of degree $r-n$ and $B_{d_B}$ times every homogeneous polynomial of degree $r-d_B$. The linear system has fewer rows than unknowns. For rational dependence on the parameters use signed maximal minors (deleting one column at a time) as the entries of $h$. This normalization is nonzero when the rank test can succeed, by Section 2. Form

$$
R_k=(h_{i+j})_{0\le i\le k,\ 0\le j\le r-k}.
$$

**Rank test.** Require $R_{n-1}$ to have row rank $n$. If using positivity instead of a separate rank test, require $J_{n-1}>0$ for either choice of $d_B$, including $d_B=n$ where this matrix precedes the loop.

For $d=n-1,n$, define $H_d$ on coefficients of homogeneous forms of degree $d$. Subtract from each form its orthogonal projection onto the polynomials of lower degree, with inner product $L(fg)$, then take the Gram matrix. The projection is well-defined because lower degrees have strictly positive Gram matrices. Set

$$
J_{r-d}=R_{r-d} H_d^- R_{r-d}^{\mathsf T}.
$$

Here $H^-$ is any symmetric generalized inverse satisfying $H H^- H=H$. Section 4 gives a diagonal plus rank-one formula for every block, so large moment matrices are unnecessary. The first matrix $J_{r-n+1}$ need not be invertible if $d_B=n+1$.

For $k=r-n,r-n-1,\ldots,1$, require $J_k>0$ and put $W_k=J_k^{-1}$. Compute the symmetric matrix $W_{k-1}$ of order $k$ by

$$
\Delta W_{k-1}
=W_k\left(J_{k+1}[1:,:-1]-J_{k+1}[:-1,1:]\right)W_k .\tag{1}
$$

The slices use Python notation. The square brackets on the right remove the first row and last column, then the last row and first column. On the left

$$
(\Delta U)_{ij}=U_{i,j-1}-U_{i-1,j},\qquad 0\le i,j\le k,
$$

where missing entries mean zero. This map from symmetric $k\times k$ matrices to skew matrices of order $k+1$ is an isomorphism. Its kernel is zero by induction on the row index and the dimensions agree. The inverse uses the update

$$
U_{ij}=(\Delta U)_{i,j+1}+U_{i-1,j+1}.
$$

Require $W_{k-1}>0$ and take $J_{k-1}=W_{k-1}^{-1}$.

**Proposition 1.** Successful completion gives a positive rule for $L$ through degree $2n$ at $n d_B$ distinct interior nodes, hence the desired optimum on nonnegative polynomials. Conversely, the presence of such a rule on $n d_B$ distinct common zeros of $q,B$ with coprime leading forms forces every test to pass for any nonzero $h$ as above. In particular these are tests of order at most $n+1$ on a single weight parameter. They do not require a continuation to other values of that parameter.

## 2. The quotient and the rank test

The top forms are not scalar or polynomial multiples of one another. In the odd case the second has a nonzero pure power of $y$, whereas the first is divisible by $x$. For even $n$, the two pure coefficients in $q_n$ are positive while the two corresponding coefficients of $B_{n+1}/y$ have opposite signs. The separate reflection symmetries force a possible linear multiplier to be a multiple of $y$.

If the two top forms had a common homogeneous factor $g$ of degree $s\ge1$ equal to their greatest common divisor, their multiples in degree $r$ would span $g$ times all forms of degree $r-s$. Indeed after dividing out $g$ the two factors are coprime. The kernel of summing their multiples consists of multiples of the reversed pair with opposite signs. Its dimension in this degree is $s-1$. The image therefore has dimension $(d_B-1)+(n-1)-(s-1)=r-s+1$, as claimed. Here $s\le n-1$ since $q_n$ does not divide $B_{d_B}$. Now $h$ kills all multiples of $g$, so $R_{n-1}$ has a nontrivial left kernel, contrary to the rank test.

Thus the leading forms are coprime. The associated graded pieces of $\mathcal A=\mathbb R[x,y]/(q,B)$ under the total degree filtration are the homogeneous quotient by $q_n,B_{d_B}$. To see this, in a combination $q f+B g$ with cancelling highest terms, coprimality makes the highest parts of $f,g$ a common multiple of $B_{d_B},-q_n$. Subtract the corresponding multiple of $(B,-q)$ and repeat. The resulting combination uses no summand of degree higher than its result. Counting homogeneous forms and the kernel just described gives dimensions $d+1$ in degrees $0\le d<n$ and $r-d+1$ for $n\le d\le r$, with zero above $r$. In particular $\dim\mathcal A=n d_B$ and $L$ induces a unique functional on this quotient, since the defining relations through degree $2n$ are annihilated. Write $T$ for this induced quotient functional, invariant under simultaneous reflection. All products in the quotient are evaluated by $T$, including those with representative degree above $2n$.

In degree $d=r-k\ge n$, the map $R_k$ sends a leading coefficient vector to its pairings under $h$ with monomials of degree $k$. It kills both leading relations including their homogeneous multiples. It has full row rank. A left-kernel relation of degree $k\le n-1$ would extend by multiplication to such a relation in degree $n-1$. Thus the map identifies the graded piece with $\mathbb R^{k+1}$. For $d=n-1$ this same map has full column rank by transposition. In particular $\ker R_{r-n}=\ker H_n$ and $\ker H_{n-1}=0$. The expression for $J$ is independent of the generalized inverse, because all columns of $R_{r-d}^{\mathsf T}$ lie in the range of $H_d$. Conversely, when $d_B=n+1$, positivity of the initial $J_{n-1}$ forces the rank test directly. When $d_B=n$, use the positive definiteness of $J_{n-1}=R_{n-1}H_{n-1}^{-1}R_{n-1}^{\mathsf T}$.

For the converse in Proposition 1 we need full rank whenever the top forms are coprime. Here is an elementary proof. A nonzero homogeneous class of degree $d<r$ cannot be killed by both $x$ and $y$. Indeed write $x f=q_n A+B_{d_B} C$ and $y f=q_n D+B_{d_B} E$. Subtract after multiplication by $y,x$. Coprimality implies $y A=x D$, $y C=x E$ because the total degree $d+2$ is below $n+d_B$. Thus $A,C$ are divisible by $x$ and $f$ is already in the ideal. Repeated multiplication sends any nonzero homogeneous class to a nonzero class of degree $r$. This last space is one-dimensional and $h$ is nonzero on it. Hence the top pairings have full rank.

## 3. Why the degree recurrence works

Suppose the quotient product pairing $T(fg)$ is positive definite on the filtration through degree $d=r-k\ge n$. For $j\le d+1$ take the degree $j$ layer to consist of classes through degree $j$ orthogonal to the lower filtration. The lower pairing permits a unique orthogonal subtraction even for the new layer $d+1$. Multiplication by $x$ or $y$ on layer $d$ has components in layers $d-1,d+1$ only. All lower components vanish by moving the coordinate across the pairing. The component in degree $d$ vanishes by simultaneous reflection.

Represent layer $d$ in the dual coordinates $R_k$ above. The Gram matrix in these coordinates is $W_k$, with inverse $J_k$. For the initial degree $d=n$ this follows from $H_n=R_k^{\mathsf T}W_k R_k$ and the generalized inverse identity. In the previous degree $d-1$ the same assertion is valid unless $d=n$ and $d_B=n+1$. In that case keep the original leading coefficients there and their metric $H_{n-1}$. The coordinate vectors in that layer are embedded by $R_n$ into a space of dimension $n+1$. All formulas below use their inverse metric only in the combination $J_n=R_n H_{n-1}^{-1} R_n^{\mathsf T}$.

Put $A_k=[I_k\ 0]$ and $D_k=[0\ I_k]$, of size $k\times(k+1)$. Raising by $y$ and $x$ from layer $d$ acts by $A_k,D_k$ respectively, since $h$ pairs a multiple with the corresponding shifted monomial. The same formulas at $k+1$ act on the preceding layer, composed with its embedding when needed. Lowering by each coordinate is adjoint to raising from the preceding layer.

For two degree $d$ layer representatives $u,v$, expand $T((yu)(xv))=T((xu)(yv))$. From layer $d+1$ the left side minus the right side has matrix $A_k^{\mathsf T} W_{k-1} D_k-D_k^{\mathsf T} W_{k-1} A_k=\Delta W_{k-1}$, where $W_{k-1}$ is the actual Gram in this new layer. From layer $d-1$ one obtains

$$
W_k(A_{k+1}J_{k+1} D_{k+1}^{\mathsf T}-D_{k+1}J_{k+1} A_{k+1}^{\mathsf T}) W_k .
$$

Their sum is zero, proving (1) even before assuming positivity in degree $d+1$. Inductively, every computed matrix is the actual new Gram matrix. The recurrence passes if and only if the quotient product pairing is positive definite.

Positive definiteness makes the two commuting coordinate multiplications self-adjoint. In a simultaneous orthonormal eigenbasis the joint eigenpairs are real common zeros of $q,B$. The constant class generates the whole quotient under polynomial multiplication, so every joint eigenspace has dimension one and the projection of the constant is nonzero. The squared norms of these projections yield positive weights. Conversely, a positive rule supported on $n d_B$ distinct common zeros gives a positive definite quotient pairing since polynomial interpolation onto those points is surjective and the dimensions agree. The rule and quotient agree on representatives through degree $r$.

## 4. Initial data without large moment matrices

Let $P_i$ be Legendre polynomials normalized at $1$, $D_i=P_{i+1}'$, $c_i=(i+1)(i+2)/2$, and $F_i(h,u)=(1-hc_i)P_i(u)+hD_i(u)$. Set $c_{-1}=c_{-2}=0$. For $0\le i\le n$ define

$$
u_i(h)=\frac{2i+1}{(1-hc_i)(1-hc_{i-2})},\qquad
l_i(h)=2^{-i}\binom{2i}i(1-hc_{i-2}).
$$

The polynomials $F_i$ are orthogonal for $\mu_h$ with endpoint value one, squared norm $1/u_i$ and leading coefficient $l_i$. In this range the norm formula is nonsingular. The formula defining $F_{n+1}$ still applies, even at a pole of the expression for $u_{n+1}$, which we never use. For the norm use successive differences of the endpoint kernels $D_i/(1-hc_i)$ in the same parity as in the isotropic calculation. In degree $d$ and first exponent parity $p$, let $j=d-i$ for each $i=p,p+2,\ldots,d$. Set

$$
v_i=1/(l_i(a) l_j(b)),\quad D_{ii}=u_i(a)u_j(b)/v_i^2,\quad
K=\sum_{i' + j'<d} u_{i'}(a) u_{j'}(b),
$$

where $i'\equiv p$, $j'\equiv d-p\pmod 2$, and $D$ here is diagonal. Then

$$
H_d=D^{-1}-\frac{vv^{\mathsf T}}{1/(ab)-K} .
$$

Indeed in the monic product basis the product pairing is diagonal. Subtracting $ab E\otimes E$ subtracts the rank-one evaluation form separately in each parity. Eliminating lower degrees by a Schur complement gives this formula because $K$ is the squared dual norm of the endpoint functional on those lower polynomials. Its denominator is positive by strict positivity through degree $n-1$.

For $g=1/(ab)-K-v^{\mathsf T}D v>0$ use $H_d^-=D+Dvv^{\mathsf T}D/g$. For $g=0$ take $H_d^-=D$, verified by multiplication. No negative $g$ occurs. Thus all initial data are rational functions of the two parameters $z,t$ and the chosen $e$. In exploratory calculations we used scaled leading coefficients $2^{-i}l_i$ for floating-point exploration. This multiplies the inverse metrics by $4^{-d}$ and is consistent with (1), which is homogeneous in successive layers.

## 5. The common zeros are interior

The angular result gives $|x|<1$ at every real zero of $q$. For the equally weighted odd case exchange gives $|y|<1$ too. For the other cases it suffices to exclude $y\ge1$ by parity. The identity

$$
F_{l+1}(h,y)-yF_l(h,y)=(1-hc_l)(P_{l+1}(y)-yP_l(y))
$$

follows from $D_{l+1}=yD_l+(l+2)P_{l+1}$. The right hand side is nonnegative for $y\ge1$ and $l\le n$ when $h=b$, by $b c_n<1$ and the ordinary three-term recurrence. Thus $F_{n+1}(b,y)\ge yF_n(b,y)>0$, and each earlier factor is no larger.

For even $n$, the two subtracted terms in $B_e$ have factors $F_n(a,x)$ and $F_{n-2}(a,x)$ of absolute value at most one, with $F_n(a,x)<1$. As $e<1$, the first term $F_{n+1}(b,y)$ strictly dominates their sum.

For odd $n$ and $0<t<1$, use the odd expansion in Section 3 of `central/path.md`. Write $r_i$ for the positive coefficients in its expansion of $ab R(x,1)$, $1\le i\le m=(n+1)/2$. The corresponding expansion at $y$ inserts a factor $F_{2i-1}(b,y)$ into each term, since these factors are normalized orthogonal increments. Thus

$$
B=(1-\textstyle\sum_i r_i)F_{n+1}(b,y)+\sum_i r_i y F_{2i-1}(b,y)
\frac{D_{2(m-i)}(x)}{c_{2(m-i)}}.
$$

The cited argument gives $\sum_i r_i<1$, $\sum_{i<m}r_i<3/4$, and $D_{2j}(x)/c_{2j}\ge-1/4$ for $|x|\le1$. The last column $i=m$ has positive constant factor one. Consequently $B\ge y F_n(b,y)(1-\tfrac54\sum_{i<m}r_i)> y F_n(b,y)/16$. This proves the support statement in Proposition 1. Simultaneous reflection averaging extends exactness through total degree $2n+1$. Since $L$ kills $q^2$, the positive rule proves equality of the two extrema.

## 6. Open induction

It remains to prove positive definiteness throughout (1) uniformly in $n,t$, for a suitable choice of the auxiliary leading form. For odd $n$ at equal weights there is no such choice. Small numerical probes suggest that the inverse matrices $J_k$ are close to diagonal after suitable diagonal scaling. Raw diagonal dominance can fail in the even case. A test of positive definiteness on the first two matrices only cannot be used as a replacement for the recurrence. No claim of uniform positivity is made here.
