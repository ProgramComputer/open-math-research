# A test at common zeros of two specified polynomials

ProgramComputer with OpenAI Codex, 26 December 2026. This note proves a conditional reduction of the total-degree case of [Cui, Ding and Wu, Conjecture 3.2, printed page 20](https://arxiv.org/pdf/2212.05045v1#page=20). See the [formal statement](SpatialTest.lean), [Lean proof](Spatial.lean) and [independent review](spatial-review.md).

## 1. What remains

Fix $k\ge4$ and $n=\lfloor k/2\rfloor$. A positive integration rule for the residual would bound the area-to-boundary ratio on the entire cone of nonnegative polynomials of degree at most $k$. To find its nodes, we need two polynomial equations. The first comes from minimizing among squares in one symmetry class. We have considerable freedom in the second. We use it to make the equations easy to solve at one end of the parameter interval.

Write $I$ for the average on $[-1,1]$ and $E$ for the average at the two endpoints. Put $C=I\otimes I$ and $B_u=(1+u)E\otimes I+(1-u)I\otimes E$. For $0<u\le1$, let $V_n$ consist of the polynomials of total degree at most $n$ with parity $n$ in $x$ and even in $y$. Set

$$
a=\inf_{p\in V_n,\ B_u(p^2)>0}\frac{C(p^2)}{B_u(p^2)},
\qquad L=C-aB_u,\qquad c=(1+u)a,\qquad d=(1-u)a.
$$

**Theorem 1.** Choose the unique optimizer $q$ with $q(1,1)=1$ given by Proposition 3 and the polynomial $H$ of Proposition 4. Suppose that for every $0<u<1$ and every common zero $(s,r)$ in the closed square,

1. the point belongs to the open square, and
2. $L(\Delta_{s,r})\ne0$, where $\Delta_{s,r}$ is the [divided-difference determinant](continuation.md) of $q,H$ at the point.

Then at degree $k$ both original infima coincide and have a common nonzero square minimizer for every $-1\le\theta\le1$. We need no prescribed root count or labeling of the nodes.

Both exclusions are hypotheses of this theorem. The [boundary theorem](../sides/README.md) now supplies the first. Global optimality across symmetry classes is a consequence of the resulting rule. We do not need it when choosing $q$.

## 2. One-dimensional ingredients

Start with $P_0=1$ and define the normalized Legendre polynomials by

$$
P_{j+1}(x)=xP_j(x)+\frac{x^2-1}{j+1}P_j'(x).
$$

The recurrence gives parity, normalization $P_j(1)=1$ and exact degree by induction. To prove orthogonality, pair with $x^i$ and integrate by parts. The boundary term vanishes. This gives

$$
I(P_{j+1}x^i)=\frac{j-1-i}{j+1} I(P_j x^{i+1})+
\frac{i}{j+1} I(P_j x^{i-1}),
$$

with the last term omitted for $i=0$. For $i<j$ the first term either vanishes by induction or has zero coefficient. The second vanishes by induction. Parity treats $i=j$.

Put $D_j=P_{j+1}'$, $\kappa_j=(j+1)(j+2)/2$ and $\mu_h=I-hE$. Differentiating the recurrence at $1$ gives $D_j(1)=\kappa_j$ by induction. We use the polynomials

$$
F_j(h)=(1-h\kappa_j)P_j+hD_j,\qquad K_j(h)=D_j/(1-h\kappa_j).
$$

Use $K_j(h)$ only where $h\kappa_j<1$.

**Lemma 2.** The polynomial $F_j(h)$ takes value one at $1$ and is orthogonal under $\mu_h$ to degrees below $j$. The polynomial $K_j(h)$ reproduces endpoint averages of its parity,

$$
\mu_h(K_j(h)f)=E(x^j f)\quad(\deg f\le j+1).
$$

Moreover $E(f^2)\le\kappa_n I(f^2)$ for $\deg f\le n$.

**Proof.** Integration by parts gives $I(D_j f)=E(x^j f)$ through degree $j+1$ because $I(P_{j+1}f')=0$. At the endpoints $D_j=\kappa_j x^j$. Substitution proves both identities. In particular $I(D_j^2)=\kappa_j$. The polynomials $D_n,D_{n-1}$ are orthogonal by parity. Projecting onto their span gives

$$
I(f^2)\ge \frac{E(x^nf)^2}{\kappa_n}+\frac{E(x^{n-1}f)^2}{\kappa_{n-1}}
\ge\frac{E(f^2)}{\kappa_n},
$$

since the squares of the mean and half-difference of the endpoint values sum to their mean square. This also shows that equality for a nonzero $f$ requires $f$ proportional to $D_n$.

## 3. The first equation

**Proposition 3.** For $0<u\le1$ there is a unique optimizer $q\in V_n$ with $q(1,1)=1$. Its coefficients and $a$ depend continuously on $u$. We have $a>0$, $c\kappa_n+d\le1$ and $L(qp)=0$ for every $\deg p\le n$. At $u=1$ we have $c\kappa_n=1$ and $q=D_n(x)/\kappa_n$.

**Proof.** The trial $D_n(x)$ gives $c\kappa_n+d\le1$ by Lemma 2. Normalize a minimizing sequence by setting the sum of absolute coefficients to one. A subsequence converges coefficientwise to a nonzero polynomial $q$. Clearing denominators gives $C(q^2)=aB_u(q^2)$. The left side is positive, so both factors on the right are positive.

By definition $L$ is nonnegative on squares from $V_n$, including those with vanishing boundary term. For $p\in V_n$ the affine function $L((p+tq)^2)=L(p^2)+2tL(pq)$ is nonnegative for every real $t$. Hence $L(qp)=0$. Other monomial tests vanish by parity.

At $0<u<1$ we have $d\kappa_n<c\kappa_n<1$. Lemma 2 gives positive definite forms on degrees through $n$ for $\mu_c,\mu_d$. Their product is positive definite on the total-degree space, as one sees by multiplying orthonormal bases. But

$$
M=\mu_c\otimes\mu_d=L+cd\thinspace E\otimes E,\qquad M(q^2)=cd\thinspace q(1,1)^2.
$$

Thus the corner is nonzero for every optimizer. Since the null space of $L$ on this block is linear, two independent optimizers would yield a nonzero one vanishing at the corner.

At $u=1$, apply the trace estimate separately to each horizontal slice. The trial attains equality. Every maximizing trace must attain equality on every slice, since the continuous nonnegative deficit integrates to zero. Each slice is thus a multiple of $D_n$. The total-degree bound forces the leading coefficient in $x$ to be independent of $y$. This proves the endpoint assertion.

Finally, along $u_i\to u$ take any convergent subsequence of rates and unit coefficient norm optimizers. Comparing to the optimizer at $u$ bounds the limiting rate above by $a(u)$, since that trial has a positive denominator nearby. The cleared equality gives the reverse bound as in the attainment argument. Every subsequential limit therefore has nonzero corner, and dividing by its corner gives the same polynomial by uniqueness. Compactness proves both continuity claims.

## 4. The second equation

We want to annul $L(Hp)$ through $\deg p\le n-1$. Using $M$ instead of $L$ introduces one correction at the corners. Even $n$ permits a combination of three orthogonal products with the same corner data. Odd $n$ uses an endpoint reproducing polynomial in the opposite parity class.

**Proposition 4.** The following choices of $H$ have degree at most $n+1$, vary continuously and satisfy the desired moment equations. At $u=1$ they equal $P_{n+1}(y)+q(x)v(y)$ for some linear or zero $v$.

**Even case.** Take

$$
H=F_{n+1}(d)(y)-(1-e)F_n(c)(x)y-eF_{n-2}(c)(x)F_3(d)(y),
$$

where the [horizontal estimate](../central/effective-even/horizontal.md) motivates the choice

$$
e=\frac{3(1-c\kappa_n)(1-d)(1+c)n(n-1)}
{2(1-6d)(1-c)(2n+1)(2n-1)(1-c\kappa_{n-2})}.
$$

All denominators are positive since $d\kappa_n<1$ and $c\kappa_n\le1$. In each of the three products the two indices sum to $n+1$, with $F_1(d)=y$ and $F_0(c)=1$. For each test monomial of total degree at most $n-1$ some exponent is below the corresponding index, so Lemma 2 kills the product under $M$. The three products take the same value $y$ at every corner. Hence $H$ vanishes there and $L(Hp)=0$. At $u=1$, $e=d=0$ and $F_n(c)=q$, giving $v=-y$.

**Odd case.** Put $m=\lfloor n/2\rfloor$ and use $K_{-2}=0$. Define

$$
R(x,y)=\sum_{i=0}^m
\big(K_{2i}(c)-K_{2i-2}(c)\big)(x)K_{n-2i}(d)(y).
$$

Here $2m<n$, so all denominators stay positive even at $u=1$. For $a_0+b_0\le n$ we claim

$$
M(Rx^{a_0}y^{b_0})=E(x^{a_0})E(y^{b_0+1}).
$$

Indeed the difference at index $i$ for $i\ge1$ pairs to zero in $x$ when $a_0\le2i-1$ by Lemma 2. For all surviving terms $b_0\le n-2i$, so the second factor reproduces the same endpoint average. The first factors telescope to $K_{2m}$, which reproduces through $2m+1=n$.

Take

$$
H=(1-cdR(1,1))F_{n+1}(d)(y)+cd\thinspace yR(x,y).
$$

At all corners $yR=R(1,1)$ by parity, so $H=1$ there. Orthogonality and the reproduction formula applied to $yp$ give $M(Hp)=cd(E\otimes E)(p)$ through degree $n-1$. This cancels the corner term. At $u=1$ we get $v=0$. These formulas also prove continuity and the degree bound.

**Conclusion of Theorem 1.** Propositions 3 and 4 provide all polynomial fields of [RowFamily](FamilyTest.lean), including exact degree of the starting polynomial in $x$ and ordinary orthogonality of $P_{n+1}$ in $y$. The two exclusions supply its last field. Apply the [starting rule](start-rank.md), [continuation](continuation.md) and [closed-weight reduction](README.md). The last step gives both parity choices of the total degree and includes the equal weights and both endpoints.
