# Independent review of the even half-degree argument

Agent-assisted open review for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726), 26 December 2026. **Pass for the stated partial theorem**, conditional on the two radial exclusions and their numerical assumptions. I found no mathematical gap in the axis arguments, determinant reduction, localization or bounded-radius limit. No Lean or Rocq verification.

## Claim and dependencies

I compared the [theorem](../limit.md) with Shumo Cui, Shengrong Ding and Kailiang Wu, [arXiv:2212.05045v1, Lemma 3.20 and (3.47), pp. 16–17](https://arxiv.org/pdf/2212.05045v1#page=16), and [Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20). This proves both equality of the infima and attainment by a nonzero square in the total-degree space for $k=2n,2n+1$ with **all sufficiently large even** $n$ and all $\theta\in[-1,1]$. The proof gives no effective threshold. The original all-degree claim remains open.

After exchanging coordinates, the denominator in Lemma 3.20 is $(1+|\theta|)(X+tY)(p)$. A nonnegative rule for $L=C-(X+tY)/z$ gives the lower bound $1/((1+|\theta|)z)$ on the ratio, including the convention of infinite ratio at zero denominator. The normalized maximizer satisfies $q(1,1)=1$ and $L(q^2)=0$, so its square has positive denominator and attains the bound.

I used the [angular result](../../angular.md), [continuation argument](../../path.md), [modified polynomial](../../bend/bend.md) and [endpoint kernel](../../axis-even/axis.md#2-computing-the-axis-polynomial). The choice $e=t/(2n)$ preserves the starting grid at $t=0$ and analyticity for $t<1$. Orthogonality of the three product terms to tests through degree $n-1$ and their corner cancellation give the same annihilation as in the continuation proof. The positive coefficient $1-e$ preserves the strict sign on the horizontal sides. The angular result excludes the vertical sides. Reflection in $s$ negates the integrated determinant, and reflection in $r$ preserves it. Thus a failure, even at $t=1$, gives an earlier simultaneous zero reducible to $0\le s,r<1$. The continuous extension argument at the terminal weight needs only a nonnegative limiting rule. Reflection averaging covers the extra odd test degree.

The [unequal-weight exclusion](../../aniso-odd/radial.md) and [equal-weight exclusion](../../axis/interior/bessel/exclusion.md) enter only at the last step. I checked that the systems and domains agree. I relied on the existing reviews of the [unequal](../../aniso-odd/review/review.md) and [equal](../../axis/interior/bessel-review/review.md) cases for the exclusions, including their numerical certificates. I did not rerun those certificates.

## Axes and uniformity

* In [the horizontal argument](../horizontal.md), the interior summands of the secular equation are $O(t/m)$, uniformly up to both ends. At $t=1$ and fixed $\delta>0$ the two end terms each tend to $1/\delta$. The interior integral is $1/3+(4/9)\log 2$. Monotonicity gives the uniform upper bound on $\delta$. If $d$ stays bounded then $t\to1$ and $\delta\ge t$ stays away from zero. The two end terms now have limits given by $1/d$ and $1/\delta$ along convergent subsequences. This gives the stated relations with $R$. As $t\to0$ the first term is $O(t)$ and the last is $O(t/\delta)$, forcing $\delta=O(t)$. In particular $\rho d/t$ stays bounded even in this limit.
* The normalizing factor from $q(s,0)$ to the horizontal $Q(s)$ is $\delta(z-t)/(t\xi_m)$. The alternating signs of $\xi_j$ make both groups of weights positive. On multiplying by $(1-aC_j)/\xi_j$ the two groups cancel in adjacent pairs except at the lower end. The derivative of the second solution uses $\Delta_s P'=(\partial_x+\partial_s)\Delta_s P$. For odd $P=P_{N_j}$ the integrated first derivative on the right contributes $(s-P(s))/u^2$. The endpoint subtraction gives the term $s(1-aC_j)/u^2$ after collecting terms. I get $\mu_b(G_{n+1})=d/(z\xi_m)$ and $\mu_b(G_3)=-2(1-6b)/3$. The ratio of the two leading coefficients $L_n/L_{n-2}$ is $(2n-1)(2n-3)/(n(n-1))$, yielding the displayed $\kappa$ with positive sign.
* The differentiated Legendre equation has potential $3/(4\cos^2\phi)$ after multiplication by $u^{3/2}$. In the variation integral, replacing $R_j(v)/\cos^2 v$ by the free cosine costs $O(\phi^4)$ because the kernel is bounded by $\phi-v$. The cosine term integrates to $3\phi\sin(\lambda_j\phi)/(8\lambda_j)$. The scaled Wronskian is $\eta_j$, bounded away from zero. At $h_0=1/\lambda_j$, $\lambda_j\sin h_0\ge2/\pi$, so the outer estimates start the singular estimate with bounded data. The homogeneous Green kernel for $0<h\le v\le h_0$ costs at most $h^{-1/2}v^{3/2}$. The Gronwall exponent is bounded by a constant times $\lambda_j^2 h_0^2$. This controls the transition through $\lambda_j u=1$ uniformly.
* When $n^2u^2<1/2$, the signed top term dominates the sum of all other absolute values by orders $n^{3/2}$ versus $O(n)$. Once $nu$ is bounded below, the small-index mixed waves cost at most $O((1+\log n)/\sqrt n)$. The singular part of the constant wave cancels up to $O(a/\sqrt u)$. At a limiting angle strictly between zero and $\pi/2$, $\kappa_0\le R$ and $s\le\mathrm{arctanh}(s)\le s/u$ give the contradiction in Lemma 5. Hence $\phi\to0$ with $n\phi$ bounded below.
* At this scale the coefficient symmetrization costs $O((1-\rho)n^{-3/2})$, identically zero at $t=1$. The two paired angles have offsets $3\phi/2$ and $-\phi/2$. A possible middle index costs $O(n^{-3/2})=o(\phi)$. Replacing the two lower halves by the common decreasing array costs $O(\phi/\sqrt n)$ in each sine sum since the relative error $O(1/j)$ multiplies $O(j\phi)$. Partial sums of $\sin(2j\phi)$ are bounded below by $-\tfrac12\tan(\phi/2)$. These facts give both assertions in (6). The phase error satisfies $\epsilon^3=o(\phi)$ even for $\phi$ of order $1/n$. Equation (9) then makes the negative part of $H$ negligible compared to $\phi$. The coefficient $g=(2/\pi)(1-4/(3D))$ is between $.33$ and $.34$. The linear terms from the two tangent expansions sum to $-\epsilon H/2-\phi H/4$ to the stated precision. Both remaining coefficients are strictly negative.
* In [the vertical argument](../vertical.md) the two differences use $D_{2k}-D_{2k-2}=(4k+1)P_{2k}$. In the integral representation, $|1-\zeta^2|^2\le4(1-r^2)$ offsets the Gaussian width of order $1/\sqrt{l(1-r^2)}$. At $r=1$ the adjacent Legendre values coincide. This gives the uniform $O(\sqrt k)$ second difference. The interior indices of $b_j$ have comparable $p_j$ over each three-term stencil. The first two products at the low end cost $O(\delta |D_n|/(\sqrt n(d+n))+\delta/\sqrt n)$ and those at the high end cost $O(\delta/n)$. For $r\ge1/2$ the auxiliary equation controls the former by $O(n^{-1/2})$ using bounded $\delta/t$. For smaller $r$ the absolute sum suffices. When $nr\to\infty$ the bounded factor $\rho d/t$ multiplies a vanishing ratio. For bounded $nr$, integrating the cosine approximation gives the sinc limit uniformly including zero. The first equation then requires $\cos v=-1$ and $\rho\to1$, contradicting the auxiliary equation.

## Determinant identity

I checked [the matrix formula](../matrix.md) independently with the original moments. Write $G=g-\sum_i w_i f_i g_i$ for the two low terms with $(w_i,f_i,g_i)$ equal to $(1-e,f_0,y)$ and $(e,f_2,g_3)$.

Write

$$
\widehat U=u^2\mu_a\Delta_s,\quad \widehat V=v^2\mu_b\Delta_r,\quad U=\widehat U-A\thinspace \mathrm{ev}_s,\quad V=\widehat V-B\thinspace \mathrm{ev}_r.
$$

Here $A,B$ denote the point-evaluation shifts, distinct from the radii in the localization argument. Put $Q_{s}(y)=Q(s,y)$ and $Q_{11}=Q(1,1)$. Let $S$ be $u^2v^2$ times the integrated determinant of $Q,G$. Extend the formula for $\mathcal L$ to general $s,r$ by the same expression. With $Q$ obtained from the product kernel scaled by $\delta(z-t)/z^2$, I get the polynomial identity

$$
\begin{aligned}
S-\mathcal L(M)-E
={}&Q(s,r)\left[
A\widehat V(g)+Br X'-\sum_i w_i\widehat U(f_i)\widehat V(g_i)+ab s G(s,1)
\right]\\
&+G(s,r)\left[-A\widehat V(Q_s)+ab s r(Q_{11}-Q(s,1))\right]\\
&+sG(s,1)\left[\delta(z-t)/z^2-abQ_{11}\right].
\end{aligned}
$$

For polynomial testing one may give $Z_0$ any constant value in each variable after differentiation. To derive the identity, integrate the product part first in $x$. For the high term, use orthogonality of $g$ against the divided difference of $\widehat U_x Q$. For each low term use

$$
g_i\Delta_r Q_s=Q_s\Delta_r g_i+g_i(r)\Delta_r Q_s-Q(s,r)\Delta_r g_i .
$$

Replacing $\widehat U,\widehat V$ in the two high terms and the term $r\widehat U(f)\widehat V(Q_s)$ by $U,V$ gives the two shift contributions in the displayed identity. The low moments reduce to $\mu_b Q=(1-b)D_n$ and $\mu_b(y^2 Q)=(1-b)D_n-\frac23(D_n-\delta D_{n-2}/\zeta)$. In the bracket $[f_2,D_n]$, the derivative difference contributes $-(2n+1)s$, so the linear coefficient before the correction is $(\zeta-(2n+1))s=\delta s$. The remaining term is $-\zeta Ksu^2$. The scaled corner average before multiplying by $-ab$ is

$$
s\big[(Q_{11}-Q(s,r))G(s,1)-r(Q_{11}-Q(s,1))G(s,r)\big].
$$

Together these give the identity. The last bracket in the identity vanishes precisely at the secular normalization. At a common zero the other two terms also vanish. Direct substitution of $Y=rv^2X/u^2$ gives Lemma 2 for arbitrary columns. Its use in localization requires $W_e=0$ and control of $E$ in addition to the two common-zero equations.

## Localization

I checked [the exclusion of unbounded radii](../localize.md) with $A=nu$, $B=nv$.

* A radius tending to zero while the other diverges contradicts the auxiliary equation on the $r$ side or the kernel equation on the $s$ side. In the latter calculation $p_0/d=O(\delta/d)$ and the remaining normalized rows cost $O(1/n)$ each with $o(1/n)$ on compact middle intervals. This justifies the lower bounds on $A,B$ used for escaping sequences.
* The scaled value and derivative columns have determinant one by the Wronskian. The difference $X_m-X_f/\lambda$ costs $O(u^2/\sqrt A)$ since $u\sqrt A/n=u^2/\sqrt A$. The two coefficients for $Y_g/\sqrt B$ are $tr$ and $dv^2/B=dv/n$. Thus its norm is comparable to $L=tr+dv/n$, including when both terms are small. The lower bound $L\gtrsim r$ follows from $B\gtrsim1$ and $d\ge(1-t)C_m$.
* In the first expansion the correction in $tY_m-Y_g/r$ beyond $-(d/r)\mathbf Y(P_{n+1})$ is $-bdv^2/r$ in the second component. This is needed since $\mu_b(D_n)=d/z$. In the reverse expansion $p_{0}^{\prime}/\delta=(4m+1)/(z-C_{m-1})$ cancels the small denominator even for $t\to0$. The two tails of the normalized errors in (4) cost $O(\sqrt\eta/\sqrt B)$, and in (5) the analogous cost is $O(\sqrt\eta/\sqrt A)$. The same bounds over all indices with $\eta$ replaced by one apply when both radii diverge, irrespective of order.
* With $B$ bounded, on middle indices the denominators $(z-tC_j)v^2$ stay bounded below and their differences are $O_\eta(1/n)$. The adjacent Legendre transfers at $r$ differ from the identity by $O_\eta(1/n)$. Hence the normalized coefficients multiplying $X_i/\sqrt A$ have size $O_\eta(1/n)$ and total variation $O_\eta(1/n)$. The oscillating two-step transfer at $s$ gives partial sums $O_\eta(1/u)$ of the derivative parts after normalization. The additive shifts cost $O_\eta(1/\sqrt A)$ after summation. This proves the needed vanishing, and interchanging coordinates works with bounded $A$ in (5).
* For $nr\to\infty$ the replacement of $\rho Y_m$ in (5) costs $O(v/(nr))$ in the normalized first row. In the second row the contraction is exactly $\rho d U(1)(1-rg(r)/z)$ by the Wronskian. Dividing by $\sqrt{AB}L$ gives a vanishing contribution even for $nr$ growing slower than $\log n$, since $u^{3/2}(1+|\log u|)$ is bounded. If $r\to0$ and $A>B$, then $u/v\to1$ and both radii diverge, so (5) still applies. The first test forces $X=o(\sqrt A)$ and $Y=o(r\sqrt B)$, and the determinant test contradicts the norm lower bounds.
* For bounded $nr$, keeping $\rho Y_m$ gives exactly (7). If $d\to\infty$, then $nL\sim d$ and $\rho\to0$, so the same contradiction follows. If $d$ is bounded, then $\rho\to R>0$ along a subsequence. The cosine and sinc limits imply (8), including the exclusion of $w=0$. The second-solution integral starts with $-n/\xi_m^2\to-\pi/2$. This gives the stated bracket limit, whose absolute value uses the orthogonality from (8). When $u\to0$, $u\gtrsim1/n$ gives $r^2+u^2(1+|\log u|)=o(\sqrt u)$. When $u_0>0$, the $E$ term contributes $+(8/3)u_0^2s_0$ and the constant column contributes $-\delta_0u_0^2\mathrm{arctanh}(s_0)$. Their combined magnitude is at most $\delta_0u_0s_0$. For $s_0>0$ the leading magnitude is at least $(\pi/2)\sqrt{u_0}\thinspace s_0d_0$, which is larger. At $s_0=0$ equality would require $|\cos w|=1$, contrary to (8).

## Bounded radii and reduction to the exclusions

* In [the radial limit](../limit.md), multiplying the secular equation by $\delta$ before taking limits gives $T$ and $TR$ from the two end terms. Interior terms sum to $\delta_0(1-\Lambda(T))$. Since $\Lambda(T)\ge\Lambda(1)=1/D>0$, the effective radial multiplier is $\delta_0/(1+R)=T/\Lambda(T)$ even when $T=0$. Only $T=1$ allows $R>0$.
* Subtracting the pure $y$ term leaves exactly the negative $D_{n-2}$ row in (2). In the remaining rows the action of (3) on unit data is $p_i z/(z-tC_j)\lesssim m/i^2$. For the value limit the first column contributes $O((i/m)^2)$, hence the complete normalized row is $O(1/m)$. No positive lower bound on the radii is needed for this step since the first Legendre limit extends to zero. Strict inequality of the two endpoint profiles from one at positive argument forces the two radii either both positive or both zero. The latter violates (1).
* With positive limiting radii the fixed shift in the [anisotropic reduction](../../aniso-odd/odd.md#3-the-common-radial-correction) changes the series coefficient to $H_j-\log(xh)-g-i\kappa/2$. Consequently $-u^2Z_{2i+1}'\to\mathcal D(xh)$ and $Z_{2i}\to-\mathcal D'(xh)/(4xh)$. The corresponding limit for $Y'$ uses $Nv^2\to2y^2$ and $d/N\to1-T$, giving $H_T(y)$. Integrating the second profile with weight $2p$ gives $\mathcal D(yl)+1-Tl^2$ with the positive constant from $\mathcal D(0)=-1$.
* The shifted first column costs $O((i/m)^{3/2})$. The second costs $O(\sqrt{m/(l+1)})$, with the same bound at the top index $j$ for its weighted average. The resulting row bound $O(1/\sqrt{i(m-i)})$ makes the outer tails $O(\sqrt\eta)$ and the inner tail $l\le\eta m$ on fixed middle rows costs $O(\eta^{3/2})$. The exceptional row costs $O((1+\log m)/n)$ even under both divided differences. These estimates require no separation of $t$ from one.
* The pure rows contribute $(1+R)\mathcal D(x)H_T(y)$ after cancellation of the constant-column terms. The mixed term containing $M_{11}$ contributes $-c\delta_0 I_T(U_x,U_y)$ because $g(r)/N\to c$. The endpoint remainder is $\delta_0(c-1)$. Dividing by $1+R$ gives exactly [equation (7)](../../aniso-odd/odd.md#3-the-common-radial-correction) at $a=x,b=y,t=T$. For $0\le T<1$ these are the hypotheses of [Proposition 1](../../aniso-odd/radial.md), without any ordering constraint.
* For $T=1$, $I_1$ is symmetric by integration by parts, so we may order the positive radii. The multiplier is exactly $D=1/\Lambda(1)$, the included upper endpoint in the [isotropic system](../../axis/interior/limit/limit.md). The [change of second solution](../../axis/interior/bessel/exclusion.md#2-normalized-determinant) leaves the determinant unchanged since its shift coefficients contain $c+D I_1(F_{\bullet}(x),F_{\bullet}(y))=0$. Thus the shifted equation implies the real one even if $c=0$. The equal-weight exclusion applies.

## Reproduction

I used Python 3.13.5 with SymPy 1.14.0 and assertions enabled. From this review directory run

~~~sh
python3 -B ../check.py
python3 -B matrix_check.py
~~~

I obtained

~~~text
PASS 15 kernel tests and 40 direct determinant tests
PASS 20 moment systems and 40 bivariate polynomial identities
~~~

The [independent script](matrix_check.py) solves monomial moment systems for the reproducer and orthogonal polynomials. It checks both row expansions, the isolated row, the two column formulas, the low moments, the three brackets, the Wronskian contraction and the polynomial identity above by direct integration. It uses the original functional throughout and treats $s,r$ as indeterminates over the rationals. The test runs through $n=4,6,8,10,12$ and the pairs $(t,\delta)=(1,11/2),(1/3,2/3),(10^{-7},10^{-7}),(1-10^{-7},17/3)$. The two distinct values $e=0,1/(2n)$ suffice by affinity for each fixed test. These finite comparisons check algebra. The uniform estimates and the limiting reduction are analytic.
