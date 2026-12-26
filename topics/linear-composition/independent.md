# Independent mathematical review of a one-step gradient example

**Agent-assisted review, 25 December 2026.** I received the proposed data and the claimed scalar bound. I reconstructed the gradient step, proved the bound from interpolation, and wrote a separate exact arithmetic check. This was a mathematical review with the candidate identified. It does not serve as the blind publication review. I did not check novelty or a formal proof.

**Verdict.** The example disproves both equalities in Conjecture 4.1 and the performance formula in Conjecture 4.2. At the proposed parameter values the true maximum over scalar contractions is $243/3200$. A two-dimensional symmetric positive definite contraction gives a strictly larger objective gap. This comparison supplies a lower bound for the unrestricted worst case. Its exact value remains undetermined by this example.

## Statement checked

I used the version of record of Nizar Bousselmi, Julien M. Hendrickx and François Glineur, [Interpolation Conditions for Linear Operators and Applications to Performance Estimation Problems](https://doi.org/10.1137/23M1575391), *SIAM Journal on Optimization* **34** (2024), 3033–3063. The relevant statements are Conjecture 4.1 on printed p. 3046 and Conjecture 4.2, equations (4.8)–(4.9), on p. 3047.

Section 2, pp. 3036–3038, defines the performance estimation problem, the gradient of the composition in (2.2), and operator bounds in (2.3). Section 4.1, pp. 3044–3045, uses $F(x)=g(Mx)$ and measures $F(x_N)-F(z)$ at the last iterate with $z$ a minimizer and $\Vert x_0-z\Vert \le R$. The normalization here is $R=L_M=L_g=1$. The symmetric class requires $mI\preceq M\preceq I$, where $m=\mu_M$. The general class allows any matrix with largest singular value at most one. The function $g$ must have 1-Lipschitz gradient and be $\mu$-strongly convex, where $\mu=\mu_g$.

The parameters are

$$
N=1,\qquad h=\frac{25}{18},\qquad \mu=\frac{11}{27},\qquad m=0.
$$

The class smoothness constant in (GM) is one. Thus $x_1=x_0-hM^{\mathsf{T}}\nabla g(Mx_0)$ even when a particular $M$ has norm below one. Conjecture 4.1 compares each class with its restriction to scalar multiples of the identity. This restriction allows arbitrary finite dimension. The general class allows both signs of the scalar.

## Direct check of the witness

Write $a=1-\mu=16/27$ and $r_+=\max(r,0)$. Take

$$
M=\mathrm{diag}(2/3,1),\quad x_0=(12,5)/13,\quad z=0,\quad v=(18,1),
\qquad g(y)=\tfrac12\Vert y\Vert ^2-\frac{a}{2\Vert v\Vert ^2}(\langle v,y\rangle-4)_+^2.
$$

The spectrum of $M$ satisfies both operator conditions, and $\Vert x_0\Vert =1$. The positive part squared is continuously differentiable, including at zero. The gradient is

$$
\nabla g(y)=y-a(\langle v,y\rangle-4)_+v/325.
$$

For any $y,y'$ the gradient difference equals $(I-a\theta vv^{\mathsf{T}}/325)(y-y')$ with $0\le\theta\le1$, by the secant slope of the positive part. When the two inputs to the positive part agree one may take $\theta=0$. The matrix has eigenvalues $1$ and $1-a\theta$ in $[\mu,1]$. This proves Lipschitz continuity of the gradient with constant one and strong monotonicity with constant $\mu$. Integrating the latter bound along a segment gives strong convexity. Since $g(0)=0$ and $\nabla g(0)=0$, the chosen $z$ minimizes the composition with value zero.

The first transformed point is $Mx_0=(8,5)/13$. The hinge argument there is $97/13$. The chain rule and the step then give

$$
\begin{aligned}
\nabla g(Mx_0)&=(42264,42323)/114075,\\
\nabla F(x_0)&=(28176,42323)/114075,\\
x_1&=(47640,-10733)/82134,\\
Mx_1&=(31760,-10733)/82134,\\
\langle v,Mx_1\rangle-4&=232411/82134.
\end{aligned}
$$

Substituting in $g$ gives

$$
F(x_1)-F(z)=\frac{8997939684239}{118392193927800}
=\frac{243}{3200}+\frac{120519325547}{1894275102844800}.
$$

## Scalar bound in every dimension

The separate scalar argument is needed because evaluating the conjectured formula alone only tests Conjecture 4.2. I used the necessity of the interpolation inequality (2.1), Theorem 2.2 on p. 3037. This avoids assuming the worst-case formula (4.5).

For $M=\alpha I$ with $0<|\alpha|\le1$, center at any minimizer $z$ of $F$ and set

$$
f(x)=\frac{F(z+x)-F(z)}{\alpha^2},\qquad t=h\alpha^2.
$$

The chain rule gives $\nabla f(x)=\nabla g(\alpha(z+x))/\alpha$. Thus $f$ is 1-smooth and $\mu$-strongly convex, with $f(0)=0$ and $\nabla f(0)=0$. In these coordinates $x=x_0-z$, $u=\nabla f(x)$, $y=x-tu$, and $w=\nabla f(y)$. The original gap is $(t/h)f(y)$ and $\Vert x\Vert \le1$. The missing case $\alpha=0$ gives a constant objective and gap zero.

The interpolation inequality gives two ways to bound $2af(y)$. The ordered pair $(0,y)$ bounds the value directly. Adding the inequalities from $(0,x)$ and $(x,y)$ eliminates $f(x)$. The resulting upper bounds are

$$
\begin{aligned}
A&=2\langle w,y\rangle-\Vert w\Vert ^2-\mu\Vert y\Vert ^2,\\
B&=2\langle u,x\rangle-\Vert u\Vert ^2-\mu\Vert x\Vert ^2
-2a\langle w,x-y\rangle\\
&\qquad-\Vert u-w\Vert ^2-\mu\Vert x-y\Vert ^2+2\mu\langle u-w,x-y\rangle.
\end{aligned}
$$

Both bounds have the same coefficient of $-\Vert w\Vert ^2$. This permits a convex combination followed by completing the square in $w$. The sign of the remaining coefficient of $\Vert u\Vert ^2$ determines which combination gives an upper bound. Define

$$
b=1-\mu t,\qquad D=1-ab^2,\qquad E=1+2b-t(1+b).
$$

Here $0<b\le1$ since $0\le t\le h<1/\mu$, and $D\ge\mu>0$.

**Case $E\ge0$.** Weight $B$ by $b/(1+b)$. Substituting $y=x-tu$ and collecting inner products gives

$$
\begin{aligned}
\frac{A+bB}{1+b}
&=\frac{a\mu b^2}{D}\Vert x\Vert ^2
-\left\Vert w-\frac{x+bu}{1+b}+tu\right\Vert ^2
-\frac{E}{\mu D(1+b)^2}\Vert Du-\mu x\Vert ^2.
\end{aligned}
$$

Thus $2f(y)\le\mu b^2/D$. With $T=243/3200$, the scaled bound is at most $T$ by

$$
128(2hTD-t\mu b^2)=27-144b^2+128b^3=(4b-3)^2(8b+3)\ge0.
$$

**Case $E<0$.** Now $t>(1+2b)/(1+b)>1$ and $t\le h<2$. Weight $B$ by $t-1$. Expanding gives

$$
(2-t)A+(t-1)B=a(1-t)^2\Vert x\Vert ^2-\Vert w-(2-t)x+u\Vert ^2+E\Vert u-x\Vert ^2.
$$

Therefore $(t/h)f(y)\le(h-1)^2/2=49/648=T-83/259200$.

**Attainment.** Set $\alpha=\sqrt{243/550}$ and use the one-dimensional function

$$
f(s)=s^2/2-(8/27)(s-11/32)_+^2,\qquad g(r)=\alpha^2 f(r/\alpha).
$$

The same secant argument verifies the curvature bounds. From $x=1$, the derivative is $11/18$ and $t=27/44$, so $y=5/8$. Then $f(y)=11/64$ and $\alpha^2 f(y)=T$. This proves that $T$ is the maximum over both scalar subclasses when $m=0$.

## Comparison with Conjecture 4.2

In (4.9) put $c=1-\mu h_0$. The root condition becomes $ac^3-3c+2=0$ on $[0,1]$. This polynomial is strictly decreasing there since $a<1$, and its root is $c=3/4$. Hence $h_0=27/44$, and at $m=0$ the projected scalar in (4.8) has square $h_0/h=243/550$. Including the prefactor $1/2$, the two entries in (4.8) are $243/3200$ and $49/648$. The witness exceeds both.

The example also works for every $0\le m\le2/3$. The matrix is still feasible, and the symmetric scalar subclass can only shrink. The first entry of (4.8) after projection is $t\mu b^2/(2hD)$ for $t=h(\alpha^*)^2\in[0,h]$. The factorization above bounds this expression by $T$ throughout that interval, irrespective of the sign of $E$. The second entry is unchanged.

The example is compatible with the lower bound in Theorem 4.3 and lies outside the unit-step case treated from p. 3047 onward.

## Reproduction

Python 3 with its standard library suffices. Run the [independent arithmetic check](independent_check.py) in the directory containing the script.

```sh
python3 independent_check.py
```

The check passed with Python 3.13.5. It prints the exact gap, excess, confirmation of the square identities and factorization, and scalar maximum. For each square identity, clearing denominators yields a homogeneous quadratic form in $x,u,w$ in one coordinate with coefficients of degree at most six in $t$. Values on the three coordinate vectors and their three pairwise sums determine that form. Seven distinct rational values of $t$ determine each coefficient polynomial. Summation over coordinates gives the identities in every finite dimension. The script checks these algebraic identities and rational evaluations. The argument above supplies the analytic inequalities. No Lean or Rocq verification is claimed.
