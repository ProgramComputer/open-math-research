# Removing the even layers of the quotient test

Reviewed strengthening of the [isotropic criterion](criterion.md) for [Cui, Ding and Wu, Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20). See the [review](paths-review.md). Set $n=2m-1$ and $\theta=0$. Retain the polynomial $Q$, its exchange $Q^\ast$, the number $\lambda$, the residual $L$ and its extension $T$ to $\mathcal A=\mathbb R[x,y]/(Q,Q^\ast)$.

**Theorem.** The square conjecture in these cases is equivalent to positive semidefiniteness of the *single* parity block

$$
H^{10}_{ij,ab}=T(x^{2i+2a+2}y^{2j+2b}),
\qquad 0\le i,a<m-1,\quad 0\le j,b<m .
$$

The full matrix is positive definite if and only if this block is positive definite. The dimension drops from $(2m-1)^2$ to $m(m-1)$. The criterion does not assume that the common zeros are simple, or that the restricted form is nonsingular. In the positive case the unique residual rule has a strictly positive mass at the origin with the formula in Lemma 1.

The idea is to recover all nonzero atoms from multiplication by *even* polynomials on the *odd* part of the quotient. The two potential problems are imaginary coordinates and the undetected atom at the origin. A coefficient sign argument excludes imaginary coordinates. We calculate the missing mass directly and prove it positive term by term.

## 1. The origin

Write $u=x^2$, $v=y^2$ and $Q=xp(u,v)$ with $d=m-1=\deg p$. Write $p^\ast(u,v)=p(v,u)$. Every coefficient of $u^a v^b$ in $p$ for $a+b\le d$ has sign $(-1)^{d-a-b}$ and is nonzero. In fact, expand the two terms of each summand in the kernel formula from [Section 1 of the criterion](criterion.md#1-constructing-the-kernel). In $D_{2i-1}(x)/x$ and $D_{2j}(y)$ the respective coefficients have signs $(-1)^{i-1-a}$ and $(-1)^{j-b}$ whenever in range, by Rodrigues' formula. The first products have $i+j=m$, and the subtracted products have $i+j=m-1$. Therefore all contributions have the indicated sign and at least one first product contributes. In particular $p(u,v)\ne0$ whenever both arguments are nonpositive.

**Lemma 1.** The class

$$
e_0=\frac{p(u,v)p^\ast(u,v)}{p(0,0)^2}
$$

satisfies $xe_0=ye_0=0$, $e_0^2=e_0$ and $T(e_0)=L(e_0)>0$. Any representing measure for $L$ through degree $2n$ has mass $T(e_0)$ at the origin.

The algebraic identities follow from the two defining relations and $e_0(0,0)=1$. The polynomial has degree $2n-2$ in $x,y$, and vanishes at every nonzero common zero. It remains to prove strict positivity.

Let $\mu$ act on polynomials of one variable $u$ by $\mu(f)=I(f(x^2))-f(1)/\lambda$. Choose orthonormal polynomials $f_i$ for $\mu$ through $i=d$ with positive leading coefficients. Also let $f_m$ be a polynomial of degree $m$ orthogonal to degrees below $m$, with arbitrary positive leading coefficient. We need no assumption on its norm. Write $h_i=f_i(1)$, $c_i=f_i(0)$ and $\rho_i=h_i/c_i$.

For $1\le i\le m$, the expression for $f_i(x^2)$ up to a positive scale is

$$
P_{2i}(x)+\frac{D_{2i-2}(x)}{\lambda-B_{i-1}} .
$$

Orthogonality follows by testing on a polynomial of degree below $i$ in $u$ and using the endpoint reproducing property of $D_{2i-2}$. Since $D_{2i-2}(0)=-2i P_{2i}(0)$ by the Legendre recurrence and derivative identity, this gives

$$
\rho_i=\frac{\lambda}{P_{2i}(0)(\lambda-C_i)},\qquad 0\le i\le m .
$$

For $i=0$ this is the constant case. The values $P_{2i}(0)=(-1)^i4^{-i}\binom{2i}{i}$ alternate with strictly decreasing absolute values. Thus $h_i>0$, the signs of $\rho_i$ alternate, and $|\rho_i|$ strictly increases.

By the reproducing property of $Q$, $p$ represents evaluation at $(1,1)$ on total degree through $d$ in $u,v$ for the product inner product $(u\mu)\otimes\mu$. In the expansion $p=\sum_{j=0}^d h_j K_{d-j}(u) f_j(v)$, $K_l$ represents evaluation at 1 through degree $l$ for $u\mu$. For any $g$ of degree at most $l+1$, write $g(u)=g(0)+u b(u)$. Reproduction gives $\mu(K_l g)=g(1)+\gamma g(0)$ for a constant $\gamma$. Taking $g=f_{l+1}$ proves $\gamma=-\rho_{l+1}$. Consequently

$$
p=\sum_{i+j\le d} h_i h_j A_{ij} f_i(u)f_j(v),
\qquad A_{ij}=1-\frac{\rho_{m-j}}{\rho_i}.
$$

For $i+j\le d$, both ratios $\rho_{m-j}/\rho_i$ and $\rho_{m-i}/\rho_j$ have sign $(-1)^{m-i-j}$ and magnitude strictly larger than one. It follows that $A_{ij}(A_{ji}-1)>0$.

On polynomials in $u,v$ $L=\mu\otimes\mu-\lambda^{-2}\mathrm{ev}_{(1,1)}$, where the evaluation uses squared coordinates. Since $p(1,1)=Q(1,1)=\lambda^2$, we obtain the strict sum

$$
L(pp^\ast)=\sum_{i+j\le d} h_i^2 h_j^2 A_{ij}A_{ji}-p(1,1)
=\sum_{i+j\le d} h_i^2 h_j^2 A_{ij}(A_{ji}-1)>0.
$$

This proves Lemma 1.

## 2. Recovering the other atoms

Necessity follows from the full quotient test. For sufficiency, let $\mathcal O$ be the total-odd subspace of $\mathcal A$. It is the orthogonal direct sum of the odd-even and even-odd coordinate parity subspaces for the bilinear form $(f,g)\mapsto T(fg)$, by reflection invariance. Their matrices agree up to exchanging $x,y$. Thus the assumed positive semidefiniteness applies to all of $\mathcal O$.

Factor $\mathcal O$ by its radical. Multiplication by $u,v,w=xy$ preserves this radical, since it is self-adjoint for the bilinear form. On the resulting real inner product space the three commuting operators admit an orthogonal decomposition into joint eigenspaces. Consider a joint eigenspace with eigenvalues $(a,b,c)$ and write $\xi,\eta$ for the orthogonal projections of the classes of $x,y$. Since $x$ and $y$ generate the odd part over the even polynomials, at least one projection is nonzero.

The algebraic relations give

$$
c^2=ab,\qquad c\xi=a\eta,\qquad c\eta=b\xi,\qquad
p(a,b)\xi=0,\qquad p(b,a)\eta=0.
$$

The coefficient signs at the start of Section 1 exclude the case $a,b\le0$, including the origin. As $ab\ge0$, we must have $a,b\ge0$ with at least one strictly positive. Choose a real pair $(s,t)$ with $s^2=a$, $t^2=b$ and $st=c$. The two vector identities yield a nonzero vector $\zeta$ such that $\xi=s\zeta$ and $\eta=t\zeta$, also when one coordinate vanishes. The last two relations show $Q(s,t)=Q^\ast(s,t)=0$. The exterior bound in the criterion places $(s,t)$ inside the cell.

For each joint eigenspace put a mass $\Vert \zeta\Vert ^2/2$ at each of $(s,t)$ and $(-s,-t)$ and call the resulting measure $\nu$. Any odd polynomial is $xF(u,v,w)+yG(u,v,w)$. Its projection to the joint eigenspace equals its value at $(s,t)$ times $\zeta$. Taking inner products shows $\nu(fg)=T(fg)$ for all odd polynomials $f,g$. Every even monomial of positive total degree is a product of two odd monomials, while both functionals vanish on odd polynomials. Therefore their only possible difference is a multiple of evaluation at the origin. Applying the difference to $e_0$ shows that

$$
T=\nu+T(e_0)\thinspace \mathrm{ev}_{(0,0)} .
$$

This is a positive measure by Lemma 1 and proves the semidefinite criterion.

If $H^{10}$ is positive definite, the radical on $\mathcal O$ is zero. Each joint eigenspace is one-dimensional since every projected odd polynomial is a multiple of $\zeta$. Thus there are $2m(m-1)$ joint eigenspaces and as many distinct pairs of opposite points. With the origin this gives $4m(m-1)+1=n^2$ distinct atoms with positive weights. Evaluation onto those atoms is surjective by polynomial interpolation and factors through the $n^2$-dimensional quotient $\mathcal A$. It is therefore an isomorphism, so the full form is positive definite. The converse follows by restriction.

**Remaining question.** Is $H^{10}$ always positive semidefinite? Its restriction to products of polynomials of total degree at most $n$ in $x,y$ is positive by the square bound. The uncontrolled quotient layers have total degrees $n+2,n+4,\ldots,2n-3$.
