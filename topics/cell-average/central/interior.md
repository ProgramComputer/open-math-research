# Splitting a double optimal square by adding a prescribed atom

Reviewed argument for [Cui, Ding and Wu, Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20), issue 726. See the [review](paths-review.md). This develops the coordinator's experiment subtracting an atom on $x=0$. Allowing the atom to move on the zero curve gives information about all nonnegative optimizers.

Write $n=\lfloor k/2\rfloor$ and suppose $n\ge3$ is odd. Let $C$ be area average on $[-1,1]^2$ and $X,Y$ the two boundary averages. Put

$$
B_\theta=(1+\theta)X+(1-\theta)Y,\qquad
\Lambda_\theta=\max_{0\ne q\in\mathbb P^n}\frac{B_\theta(q^2)}{C(q^2)},\qquad
L_\theta=C-B_\theta/\Lambda_\theta .
$$

Assume the [full quotient matrix](criterion.md) is **positive definite** at $\theta=0$. This is stronger than the positive semidefiniteness required by that criterion. By the [odd block theorem](odd.md) it suffices to prove strict positivity on the odd-even block alone. The existing exact checks give this hypothesis for $n=5,7,9,11,13,15$.

**Theorem.** For some $\varepsilon_n>0$, the square conjecture holds whenever $|\theta|<\varepsilon_n$, at both $k=2n$ and $k=2n+1$. For $0<|\theta|<\varepsilon_n$ the following stronger conclusions hold.

1. The residual has uncountably many distinct positive cubature rules with at most $n^2+4$ interior nodes each.
2. If $q_\theta$ is a maximizing square root, every nonzero nonnegative optimizer is a positive multiple of $q_\theta^2$ for $k=2n$. For $k=2n+1$ the complete list is $q_\theta^2$ times a nonzero affine function nonnegative on the cell.

At $\theta=0$ there is a unique residual rule. For $k=2n$ the nonnegative optimizers are precisely the nonzero positive semidefinite quadratic forms in the two maximizing roots $Q,Q^\ast$. Thus at a small nonzero anisotropy the optimizer at even degree becomes unique up to scale, while the rule representing the residual ceases to be unique.

The interval is existential and degree dependent. In particular, this result gives open neighborhoods of zero for the twelve degrees in [Section 5 of the criterion](criterion.md#5-exact-checks-of-the-quotient-form). It gives no numerical lower bound on their widths.

## 1. Crossing points and small perturbations

Exchange coordinates to take $\theta\ge0$. By the [angular theorem](angular.md), choose $q_\theta$ odd in $x$ and even in $y$, with $q_0=Q$ after normalization. In this fixed parity block the top eigenvalue is simple, so $q_\theta$ varies continuously at zero. One can also see continuity by choosing a fixed norm and positive leading coefficient and applying compactness and simplicity. The second root at zero is $G=Q^\ast$, even in $x$ and odd in $y$.

At zero the $n^2$ distinct common zeros of $(Q,G)$ are interior by the quotient argument. Evaluation on them identifies the quotient with $\mathbb R^{n^2}$, because the quotient has that dimension and polynomials interpolate arbitrary values on the points. Each crossing is transverse. Indeed if the gradients at a zero had a common nonzero perpendicular direction, the directional derivative there would kill the ideal. It would give a nonzero derivation at the corresponding point of $\mathbb R^{n^2}$. Such a derivation vanishes on each coordinate idempotent by differentiating its square, hence vanishes identically.

Every sufficiently small perturbation of the coefficients of the pair within degree $n$ therefore has $n^2$ distinct transverse interior intersections, one near each original point. This follows from the implicit function theorem. There are no other intersections, since strict dominance of the pure leading terms persists and gives quotient dimension $n^2$ by [Section 3 of the criterion](criterion.md#3-geometry-and-quotient). Moreover the fixed rectangular monomial basis remains an interpolation basis on those points. The same degree control holds for the ideal. A polynomial of degree at most $r$ vanishing at all the intersections is a combination of the two perturbed polynomials with multipliers of degree at most $r-n$. A negative degree bound means the zero polynomial.

## 2. Prescribing a positive node on the curve

Choose any compact subset $K$ of the interior of the cell on which $G$ never vanishes. For sufficiently small $\theta>0$, uniformly in $z\in K$ with $q_\theta(z)=0$, we construct a positive rule for $L_\theta$ containing $z$.

Let $D_\theta$ represent $L_\theta(fg)$ on the even-odd block of $\mathbb P^n$ in a fixed basis, and let $v_z$ represent evaluation at $z$. Here even-odd means even in $x$, odd in $y$. The angular theorem gives $D_\theta>0$ for $\theta>0$, while $D_0$ is positive semidefinite with one-dimensional kernel spanned by the coefficient vector of $G$. Define

$$
w_{\theta,z}=\frac{\det D_\theta}
{v_z^\mathsf T\thinspace \mathrm{adj}(D_\theta)v_z},
\qquad
g_{\theta,z}=\frac{\mathrm{adj}(D_\theta)v_z}
{v_z^\mathsf T\thinspace \mathrm{adj}(D_\theta)v_z}.
$$

We identify a coefficient vector and its polynomial. At $\theta=0$ the adjugate is a positive multiple of the outer product of the coefficient vector of $G$ with itself. Thus the denominator stays uniformly positive near zero on $K$. We have $w_{\theta,z}>0$, $w_{\theta,z}\to0$ and $g_{\theta,z}\to G/G(z)$ uniformly. Also $g_{\theta,z}(z)=1$.

Let $E_z$ be the probability measure averaging the four coordinate sign changes of $z$, counting repetitions. In a fixed parity block its product form is evaluation at $z$ times itself. Subtract the atom orbit to obtain

$$
R_{\theta,z}=L_\theta-w_{\theta,z}E_z .
$$

The identity $D_\theta g_{\theta,z}=w_{\theta,z}v_z$ shows that $R_{\theta,z}$ kills $g_{\theta,z}h$ whenever $\deg h\le n$. This extends to all parity blocks by the independent reflections. It also kills $q_\theta h$ for all such $h$, since $q_\theta$ is a maximizing root and vanishes on the chosen orbit.

The pair $(q_\theta,G(z)g_{\theta,z})$ tends uniformly to $(Q,G)$. Hence it has the interior intersections and interpolation basis of Section 1. Interpolate $R_{\theta,z}$ on the rectangular basis by weights on those $n^2$ points. These weights are continuous in the coefficients and moments, since the evaluation matrices remain invertible. They converge uniformly on $K$ to the strictly positive weights of the original residual rule. Thus they stay strictly positive. Exactness through degree $2n$ follows from the ideal degree bound and the two annihilation identities. The pair and the residual are invariant up to signs under each reflection, so uniqueness of the interpolation weights makes the rule reflection invariant. This gives degree $2n+1$ as well. Adding back $w_{\theta,z}E_z$ yields the required positive rule for $L_\theta$. The extra nodes are separate from the interpolated ones since $g_{\theta,z}(z)=1$ and the polynomial has fixed parity.

## 3. The rate at which the extra mass appears

Define

$$
\Delta=\frac{X(Q^2)-Y(Q^2)}{C(Q^2)}.
$$

Then $\Delta>0$. Indeed the [angular proof](angular.md#3-identifying-the-parity-and-excluding-exterior-roots) gives two positive definite trigonometric blocks for $Q$ at equal directional weights. Write their diagonal values as $a(\alpha)$ and $b(\alpha)$. On the two boundaries the square values are $(a+b)^2$ and $(a-b)^2$. The difference $4ab$ is strictly positive except possibly at finitely many angles, and both use the same integration weight.

The simple eigenvalue in the chosen parity block is differentiable at zero. Differentiating its Rayleigh quotient, the terms due to the varying eigenvector vanish by stationarity. Exchange of coordinates therefore gives

$$
\Lambda_\theta=\Lambda_0+\Delta|\theta|+o(|\theta|).
$$

In particular the square optimum has a nonzero one-sided slope at zero for every odd $n$, even without any assumption about the quotient form. When the latter is positive definite the optimum on the full nonnegative cone has the same cusp after taking the reciprocal.

The prescribed mass also has a strictly positive right derivative. For fixed $z\in K$, the formulas for $g_{\theta,z}$ and $w_{\theta,z}$ give a differentiable branch from the right, whether or not $q_\theta(z)=0$. Differentiate $D_\theta g_{\theta,z}=w_{\theta,z}v_z$ against the fixed coefficient vector of $G$. The term containing $D_0$ drops out, and $G$ exchanges $X$ and $Y$ relative to $Q$. Thus

$$
\left.\frac{d w_{\theta,z}}{d\theta}\right|_{0+}
=\frac{\left.\frac{d}{d\theta}L_\theta(G^2)\right|_{0+}}{G(z)^2}
=\frac{2\Delta C(Q^2)}{\Lambda_0 G(z)^2}.
$$

The rule in Section 2 requires $q_\theta(z)=0$. The derivative computation describes the coefficient in the formula used to construct that rule.

## 4. Consequences for the nonnegative cone

Apply the implicit function theorem locally to the curve $q_\theta=0$ at each original intersection of $(Q,G)$. In a small neighborhood the curve contains a connected regular real analytic arc through the nearby intersection of $(q_\theta,G)$. To make the choice uniform in $\theta$, use one coordinate as parameter on a fixed small interval around the original point. The other coordinate is a function of this parameter and of the coefficients, continuous under perturbation and real analytic in the parameter. Transversality gives a smaller closed interval of positive length away from the crossing on which $|G|$ stays uniformly positive for all small $\theta$. Take a compact interior neighborhood of each such subarc, disjoint from the zero set of $G$, and use their finite union as $K$ in Section 2.

For every small $\theta>0$ this gives a positive rule with any prescribed point on any of the selected subarcs. In particular the square bound holds on the whole nonnegative cone, and the equality on $q_\theta^2$ proves sharpness. There are uncountably many rules because each has finite support and their union contains an arc.

Let $p$ be any nonnegative optimizer of degree at most $2n+1$. Every point on the chosen subarcs occurs with positive weight in at least one rule, so $p$ vanishes there by $L_\theta(p)=0$. By real analyticity it vanishes on the connected regular arcs through all $n^2$ intersections of $(q_\theta,G)$.

We record the elementary divisibility argument to handle possible reducibility of $q_\theta$. Any polynomial $h$ of degree at most $2n+1$ vanishing on all the arcs is divisible by $q_\theta$. Indeed the degree bound in Section 1 writes it as $h=q_\theta a+G b$ with $\deg b\le n+1$. The factor $G$ does not vanish identically on any arc, so $b$ also vanishes on them. Repeating the argument gives $b=q_\theta c+G e$ with $\deg e\le1$. Again $e$ vanishes on all the arcs, hence at all crossings, and the degree bound implies $e=0$.

Consequently $p=q_\theta h$. At each interior zero of $p$ its gradient vanishes by nonnegativity. Since the arcs are regular, $\nabla p=h\nabla q_\theta$ there implies $h=0$ on them. A second application of divisibility gives $p=q_\theta^2 r$ with $\deg r\le k-2n$. Nonnegativity of $r$ follows by continuity from the complement of the zero set of $q_\theta$. Conversely every nonzero such product with $r\ge0$ attains equality because $L_\theta(q_\theta^2)=0$ and $L_\theta$ kills the two odd terms by reflection symmetry. Every nonzero nonnegative polynomial has positive area average, so equality implies the boundary denominator is positive.

Finally at $\theta=0$ and $k=2n$, a nonnegative optimizer vanishes at all $n^2$ intersections and has zero gradient there. Write $p=Q a+G b$ with $\deg a,\deg b\le n$. Transversality forces $a=b=0$ at each intersection. Applying the ideal degree bound again expresses both as constant linear combinations of $Q,G$. The resulting quadratic form in $Q,G$ must be positive semidefinite since the pair maps an interior neighborhood of a transverse zero onto a neighborhood of $(0,0)$. Every nonzero positive semidefinite quadratic form conversely attains equality by the two annihilation identities.
