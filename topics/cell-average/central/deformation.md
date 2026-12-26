# A three-variable obstruction to the odd isotropic conjecture

Reviewed continuation argument for [Cui, Ding and Wu, Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20). See the [review](paths-review.md). Use the [isotropic notation](criterion.md) and the [odd block theorem](odd.md) with $n=2m-1$, $d=m-1\ge1$ and $\theta=0$.

**Proposition.** If the conjecture fails at this half degree, then three explicitly given polynomials have a simultaneous real zero in the range

$$
C_m<z<\lambda,\qquad 0\le s<1,\qquad 0\le t<1.
$$

The equations are $A_z(s,t)=B_z(s,t)=W_z(s,t)=0$ from Sections 1 and 2 below, after clearing positive denominators. The restriction $z<\lambda$ is equivalent to $\sum_i r_i(z)>1$ using the [scalar equation](criterion.md#1-constructing-the-kernel). The coefficients require only moments of degree within the original problem. Thus a uniform proof that this real system has no solution would settle all odd half degrees at equal directional weights. A solution alone would be inconclusive. It identifies a singularity on a deformation of the desired form.

In fact, the absence of such zeros on $C_m<z<\lambda$ is equivalent to positive definiteness throughout this open interval. If the absence extends to $z=\lambda$, the full quotient form is positive definite at the target, giving the [nearby anisotropy theorem](interior.md) as well.

The proof connects a positive product rule to the odd block at the optimal square weight. Only the first loss of positive definiteness needs attention. At this event a real common root must also kill one explicit polynomial obtained from the bivariate Bézoutian. The argument needs no assumptions on multiplicity or the reality of roots at the target.

## 1. The path

For $C_m<z\le\lambda$, write $\mu_z=I-E/z$ in $x$ and use its push-forward under $u=x^2$ in the squared variables. Use $Q_z$ from the criterion. Normalize $Q_z(x,y)=l_z x A_z(u,v)$, where $v=y^2$ and $A_z$ is monic in $u$ of degree $d$. Set

$$
B_z(u,v)=v A_z(v,u),\quad
\kappa_z=1/Q_z(1,1),\qquad
L_z=\mu_z\otimes\mu_z-\kappa_z E\otimes E .
$$

At $z=\lambda$ this is exactly the original residual. The kernel property gives $L_z(Q_z h)=0$ for $\deg h\le n$, by restricting $h$ to its odd-even part. Exchange yields the same property for $Q_z^\ast$. At $z=C_m$ use $\kappa_z=0$ and $x A_z$ equal to the monic multiple of $D_n(x)$. These definitions are continuous by the kernel formula, since only $U_n$ has a pole. The same annihilation follows by continuity for the monic polynomials.

For the odd block take the algebra $\mathcal B_z=\mathbb R[u,v]/(A_z,B_z)$ and let $\tau_z$ agree through degree $2d$ with

$$
\tau_z(f)=L_z(x^2 f(x^2,y^2)).
$$

Indeed this correspondence sends the relation $A_z$ to a multiple of $Q_z$, and $B_z$ to a multiple of $Q_z^\ast$. The residual kills each such relation through the required degree. The leading coefficient bound from [Section 2](criterion.md#2-two-scalar-bounds) applies along the whole path because $S(z)\le S(\lambda)<1$. Thus $A_z,B_z$ have coprime leading forms with dominant terms $u^d,v^{d+1}$ respectively. The same simultaneous elimination and dimension argument as for $Q,Q^\ast$ gives the basis $u^i v^j$ for $0\le i<d$ and $0\le j\le d$. Its maximum degree is $2d-1$, so $\tau_z$ is well defined, unique and continuous. In this basis the matrix of $\tau_z(fg)$ at $\lambda$ is exactly $H^{10}$. All multiplication matrices also vary continuously. The same leading argument applies to the original pair $x A_z(x^2,y^2)$ and $y A_z(y^2,x^2)$, so $L_z$ has a continuous extension to their full quotient just as in the criterion. The map $f(u,v)\mapsto x f(x^2,y^2)$ identifies $\mathcal B_z$ with the odd-even part of that quotient. Indeed it respects both defining relations and maps the displayed basis bijectively to the corresponding rectangular parity basis. Its product form is exactly $\tau_z(fg)$ by uniqueness.

At $C_m$ the form is positive definite. To see this directly, the relations reduce by independent univariate divisions using $D_n(x)$ and $D_n(y)$. For products of two basis monomials in $x f(x^2,y^2)$, each separate degree is at most $2n-2$. Each division preserves the product functional since $\mu_{C_m}(D_n h)=0$ when $\deg h\le n$. On degrees through $n-1$ the univariate inner product for $\mu_{C_m}$ is positive definite by Cauchy–Schwarz and $D_{n-1}(1)<C_m$. Therefore its product is positive definite on the required subspace.

## 2. An explicit polynomial detecting singularity

Suppress $z$ in this section. Define the polynomial $\mathcal D$ by taking the determinant

$$
\mathcal D(u,v;s,t)=
\det\begin{pmatrix}
\frac{A(u,v)-A(s,v)}{u-s}&\frac{A(s,v)-A(s,t)}{v-t}\\
\frac{B(u,v)-B(s,v)}{u-s}&\frac{B(s,v)-B(s,t)}{v-t}
\end{pmatrix}.
$$

Both divided differences are taken as polynomials, including at coincident arguments. The total degree across the four variables is at most $2d-1$. Put

$$
W(s,t)=\tau_{u,v}(\mathcal D(u,v;s,t)).
$$

This is explicit because for $i+j\le2d-1$ the needed moments are

$$
\tau(u^i v^j)=
\left(\frac1{2i+3}-\frac1z\right)
\left(\frac1{2j+1}-\frac1z\right)-\kappa_z .
$$

**Lemma.** The bilinear form $\tau(fg)$ is singular precisely when multiplication by $W$ is singular on $\mathcal B$. Equivalently $A,B,W$ have a common complex zero. No assumption of simple roots is needed.

Work modulo the two relations in both pairs of variables. Multiplying the divided-difference matrix by the column $(u-s,v-t)$ gives zero. Multiplying further by the adjugate shows that $(u-s)\mathcal D=(v-t)\mathcal D=0$. Hence $f(u,v)\mathcal D=f(s,t)\mathcal D$ for every polynomial $f$.

Let $\rho$ return the coefficient of $u^{d-1}v^d$ after reduction to the basis. It vanishes on degrees below $2d-1$, so $\rho_{u,v}(\mathcal D)$ is constant. We show this constant $c$ is positive. Write $F=\sum_{i=0}^d a_i u^i v^{d-i}$ for the leading form of $A$, with $a_d=1$, $a_i\ge0$, $\sum_{i<d}a_i=S(z)<1$. The leading form of $B$ is $v F(v,u)$. At $s=t=0$ the part of $\mathcal D$ of degree $2d-1$ is

$$
v^d\thinspace \frac{F(u,v)-a_0 F(v,u)}{u}.
$$

Its coefficient at $u^{d-1}v^d$ equals $1-a_0^2$. The sum of the absolute values of its remaining coefficients is at most $(1+a_0)(S(z)-a_0)<1-a_0^2$. Also $|\rho(u^i v^{2d-1-i})|\le1$ for all indices. Indeed if any such value had magnitude above one, choose an index of maximum magnitude. Its monomial is outside the basis and the leading elimination equation would bound this magnitude by $S(z)$ times itself. Terms of lower degree do not contribute. This proves $c>0$.

We have proved $\rho_{u,v}(f(u,v)\mathcal D)=c f(s,t)$. Thus $\rho(fg)$ is nondegenerate. Applying $\tau$ in the other variables, with the identity moving $f$ through $\mathcal D$, gives

$$
c\tau(f)=\rho(f W).
$$

More explicitly, first applying $\tau$ in $u,v$ gives $f(s,t) W(s,t)$. Applying $\rho$ in $s,t$ instead gives $c f(u,v)$, because the same constant $c$ occurs for the reversed contraction. To verify the latter assertion, take any basis. If $D$ is the coefficient matrix of $\mathcal D$ and $R$ the matrix of $\rho(fg)$, the first contraction is $D^\mathsf T R=cI$. Thus $D=c R^{-1}$ is symmetric.

The identity proves the first equivalence. If multiplication by $W$ fails to be invertible, its nonzero kernel is invariant under commuting multiplication by $u$ and $v$. Over $\mathbb C$ these have a joint eigenvector there, and its eigenvalues annihilate $A,B,W$. Conversely evaluation at a common zero is a nonzero functional killing the image of multiplication by $W$. This proves the lemma.

## 3. The first singularity

Suppose the original conjecture fails. By the odd block theorem the form at $\lambda$ has a strictly negative direction. Continuity and the positive starting form imply a first singularity $z_0$ strictly between $C_m$ and $\lambda$. Before $z_0$, multiplication by $u,v$ is self-adjoint for a positive inner product. In fact all joint eigenpairs there satisfy $0<s<1$, $0\le t<1$.

To justify the lower bounds, use the odd block as in [Section 2 of the odd block proof](odd.md#2-recovering-the-other-atoms), with the full ideal generated by the normalized $Q_z,Q_z^\ast$. Both odd parity blocks are positive definite by exchange. The same sign argument for $A_z$ excludes two nonpositive squared coordinates, and the operator $xy$ forces the product of the squared coordinates to be nonnegative. On the odd-even subspace multiplication by $u$ has no zero eigenvalue. Indeed this subspace is generated by $x$ over $\mathbb R[u,v]$, and $u=0$ would give $xy=0$ on the corresponding joint eigenspace. If $v>0$, the identity $(xy)y=vx$ forces the projection of $x$ to vanish. If $v=0$, the constant coefficient of $A_z$ rules out that eigenpair.

For the upper bounds use the exterior argument of [Section 3 of the criterion](criterion.md#3-geometry-and-quotient). It requires the normalized last coefficient $r_m(z)/\sum_i r_i(z)>1/5$. For $i<m$ and $j=m-i$,

$$
\frac{r_i(z)}{r_m(z)}
=\frac{(4i-1)B_j}{4m-1}
\frac{(z-C_m)(z-1)}{(z-C_i)(z-B_j)}
\frac{z-C_{m-1}}{z-C_{i-1}} .
$$

The middle fraction is increasing by the calculation for $S(z)$, and the last is nondecreasing. The desired bound follows at once from the bound at $\lambda$. Thus every real common zero of $Q_z,Q_z^\ast$ lies strictly inside the cell.

At $z_0$ the spectra of multiplication by $u,v$ are still real and in $[0,1]$ by continuity of the roots of their characteristic polynomials. The lemma now supplies a real common zero $s,t$ of $A_{z_0},B_{z_0},W_{z_0}$. Taking real square roots gives a common zero of $Q_{z_0},Q_{z_0}^\ast$, so the upper bounds are strict. The point $(0,0)$ is impossible since $A_{z_0}(0,0)\ne0$. We retain the lower bound $s\ge0$ because a limit of positive coordinates can be zero at a first singularity.

Every real triple in the stated range forces singularity by the lemma. Conversely the first singularity supplies such a triple, by the same argument whether the parameter interval ends just before $\lambda$ or includes it. This proves the equivalence concerning the whole path. A triple at some earlier $z$ does not determine the signature at $\lambda$.
