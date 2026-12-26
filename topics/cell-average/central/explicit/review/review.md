# Independent review of the even localization estimate

**Verdict — mathematical pass.** This was a fresh agent-assisted review for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726), 26 December 2026. I checked the four arguments in `projection.md`, `transfer.md`, `heads.md` and `mixed.md` against the definitions in the continuation, modified rule, matrix and even-interior arguments. I also checked their combination in the accompanying README.

Take even $n=2m\ge4$, $N=n+1$, $1/4\le t\le1$ and the specified effective bend. For $0<s,r<1$ the triple $Q=G=W_e=0$ is impossible with the **selected row radius** $R\ge2^{24}$. In particular every such triple has $\max(Nu,Nv)<1.16\cdot2^{24}$. The extra factor matters because the order can put the larger radius in the column when $r\le1/2$. In this case $u/v\le2/\sqrt3<1.16$. The result leaves the corner region open, and gives no exclusion here for $0<t<1/4$. It does not resolve the square conjecture. There is no Lean or Rocq verification.

All quantitative estimates below assume the contrary case $R\ge2^{24}$, which forces $N\ge2^{24}$ and $m\ge2^{23}$.

## Projection and signs

I used the integrated determinant in the continuation argument, with $B_e$ as in the modified rule. Its rescaling in the matrix identity is positive on this domain. In the earlier projection lemma, the only needed normalization is $-\beta V(g)-\gamma v^2g(r)=1$. It holds by the Wronskian for the new $\ell=d/(tN^2)$, including at $t=1/4$. In particular the argument remains valid when $p\beta=0$ by the polynomial identity in the four projection coefficients. We never infer that either factor is nonzero.

For the degree-zero input one must take the derivative at degree one. With the shift fixed in differentiation, $u^2Z_1'(s)=s$, hence $H(1)=sp-u^2Z_N(s)$. On positive even degrees the extra moment term cancels the endpoint subtraction. On derivatives this follows from $\mu_a(D_{2i})=1-aC_i$. The corresponding cancellation holds with $r,b$ in $J$. The recurrence gives $F=XD_n(s)+spM_f$ from $P_n=sP_N+u^2D_n/N$ and the two preceding degrees. The identical decomposition at the level of solutions uses fixed coefficients.

I independently recovered the two changes to the old tensor expression, in order,

$$
-sp\delta(1-b)\beta(1-r^2F/z),
\qquad -sp\thinspace r^2\beta(1-b)M_f .
$$

The first uses $D_n(r)-FJ(D_n)=-d\beta$ at $G=0$. Subtracting both changes from $p\beta E$ cancels the terms containing $F/z$ by $\bar f-F=ehv^2 f_2$. The remaining coefficient of $-e\zeta Ku^2$ is $cv^2+r^2(1-hv^2)=E_1$. This verifies the sign of the correction. In the first expansion the index zero contributes $\rho D_n-\rho d D_{n-2}/T_{m-1}(t)$ in the second variable. In the other expansion it contributes $c_0 f_0$ in the first. The common pure term combines with the correction using $\rho d(1-a)=\delta(1-b)$. This yields exactly the two formulas for $B_0$.

For the four terminal states I obtained the first entries $1,tr^2/L^2,-spM_f,-d\beta$ and the second entries $0,rdv/(NL^2),pXN/u,\beta trN/v$. In particular the norm of the last state is $|\beta|LN/v$ and $|\beta|L\le |V_N|$ by Cauchy–Schwarz in the second variable. The norm of the third is at most $(N/u)|p|(1+51/N)$. The vertical solution for $J$ has norm $r/L$, bounded by $4$ and by $\sqrt{1+4/(Nv)^2}$ since $d\ge(1-t)N^2/2$. The other scalar bounds follow from the bend and $\delta<6$. Substituting the states into the top $W_m$ gives the cancellation in each order, including the factor $u^2$ in the second. This supplies the initial bound $3b_0\eta$ used in the mixed sums.

## Transfer

Let $M_l$ be the backward matrix before length normalization. Direct multiplication using $x^2+w^2=1$ gives $M_l^{\mathsf T}D(l)M_l=(l-1)D(l)/l$. Thus each step preserves the **same** $D(l)$ on its two normalized arguments. Between steps the normalized smaller eigenvalue decreases as the index decreases. For $k<N$ the final form used is at $k+1$, giving the ratio $(2kw+w+1)/(2kw+w-1)$ in estimate (2). For $k=N$ the bound follows directly. All the forms used are positive definite for $kw\ge1$. The unscaled matrices are contractions without that restriction.

Below the transition index $K$, summing the second component after division by its index costs at most $w\log(K/k)$ times the bound on $|U_K|$. For $w\le1/3$ the exponential comparison has maximum $(8/3)\exp(-5/8)$. For $w>1/3$ the only ratio $K/k>2$ is $3/1$, handled by the factor $1/2$ in the last step. The partial sum of derivatives has telescoping coefficients from $c_i=i+3/4-1/(4(4i+3))$. Since $c_i-c_{i-1}\le1.02$ for $i\ge2$, multiplying the sum bound by $w\sqrt N$ gives at most

$$
\frac{2.5}{\sqrt2}\left(\frac{12}7+2.04(\sqrt b-1)+\sqrt{b+1}\right)\le6\sqrt b .
$$

For the usual solutions, $L'(\theta)\le0$ in the energy argument, so the energy derivative $-L'(Y')^2/L^2$ is nonnegative. At $\pi/2$ the two orthogonal initial data follow from odd degree, parity and the Wronskian. The Wallis bounds suffice for both lengths. For the limiting argument, $w^{3/2}P_k'=xY/(2w)-Y'$ at fixed $w>0$. Dividing by $k$ makes the $Y$ term negligible in the energy comparison as odd $k$ tends to infinity. Propagating from those terminal indices proves (4) also for even target indices. This avoids any need for a large-degree approximation uniform as $w$ tends to zero.

## Leading terms

I checked the secular estimate at $C_m+5.6$. At $t=1$ the two end terms are bounded by $1/5.6$ separately, and the interior majorant in the effective horizontal proof uses only $z\le C_m+6$. For $m\ge2^{23}$ the full upper bound is below $0.998923$. The resulting $\delta$ bound gives $\rho d<5.600001$.

In the second order, the bend gives the displayed expression for $A$ after canceling $(1-a)(z-t)/(z-1)=1-b$. Thus $-2\le A\le0$ in the horizontal band. The real second solution is shifted by $-\mathrm{arctanh}(s)P_N(s)$, so the sign in $q=\mathrm{arctanh}(s)+As$ is essential. The two energy bounds give the loss in (1) using $d/L=N/(v\sqrt{1+x^2})$. The extra $asp$ loss is at most $3N^{-3/2}$. Together with $135/R$ it is below $10^{-5}$. The cross term in (2) follows from $f_0=\delta W_m(1)$ and its product with $J(1)$ costs at most $132/R$.

For the phase test, adding $\lambda Q$ to $g(r)/r-F$ cancels the top derivative in $s$ up to the stated remainder. The absolute coefficient bound uses $(N+2i+2)(N+2j)\ge2N^2$. Both factors exceed $N$ and their sum is $3N+1$. Under the contrary assumption $Nr\le2.38$, the right side in (5) costs less than $241$ before division by $|\xi_m|>3200$. The phase approximation is uniform down to zero, so averaging the derivative on $[0,r]$ incurs no additional $1/r$ loss. The cosine and sine lower Taylor bounds give more than $0.17$ on $[\pi/2,2.38]$, contradicting the upper bound $0.081$.

The comparison with $H_\ast$ uses its positivity only at the smaller argument $0.424 b_\ast$. Consequently replacing $\rho$ by its upper bound is safe even if $H_\ast(x)$ itself is negative. The derivative comparison and the endpoint bound below give $B_0>0.23$. For $r>1/2$ the loss in $B_\ast$ is below $0.028$. The two further first-order losses are below $0.017$ and $0.034$ by the terminal states and $|1-(2N-1)v^2/N|\le1$. The second order uses (3) directly. Both give $B_0>0.90$.

## Mixed sums

I verified the relative change estimate by factoring the ratio into the change in $(4j+1)/T_i(\alpha')$ and $T_j/T_{j-2}$. The first factor lies in $[1-1/j,1+1/j]$ and the second in $[(i/(i+1))^2,1]$. The exact cancellation in $W_{j-1}-(T_j/T_{j-1})W_j$ leaves $P_{2j-2}-P_{2j}$ with the stated positive sign. The damping step is only used for $j\ge2$. This proves the three column bounds by recurrence and the direct estimate. For the ordinary derivative sum the integral of $\min(6,2.43/x^{3/2})$ on the positive half-line is $18(2.43/6)^{2/3}<11$.

In the small-column argument the partial sum bound is applied only up to $l=m-k\le m-1$. Summation by parts contributes the endpoint $a_lY_k$ and the differences $a_iY_j-a_{i+1}Y_{j-1}$. Substitution of the recurrence gives the coefficients in (4) since $6.01\cdot7.51<48$. For $E$ the integral of $\min(1,ix)i^{-3/2}$ over $i>0$ is $4\sqrt x$. The other half costs at most $16.1\cdot5/\sqrt2<57$. The tail has $j<k$, hence $j<N/R$, and the endpoint has $k\ge N/R$. These opposite rounding directions are needed for the integral comparisons. They include $k=1$ with an empty tail.

The large-column estimate decreases in $S$ and $R$ on its stated range. After the bounds on $S$ in the other two cases, each term is a nonnegative multiple of $(\log R)^j/R^a$ with $j\le2$ and $a\ge1/2$. These terms decrease for $R\ge2^{24}$. The comparisons at the cutoff below therefore suffice. In particular $|S_1|+|S_2|<0.18+0.038<0.22$ in all cases. This contradicts $0=B_0+S_1+S_2$.

## Reproduction

Use Python 3.10 or later with its standard library and assertions enabled. From the directory containing this report run

~~~sh
python3 -B checks.py
~~~

The [independent script](checks.py) uses rational comparisons, integer square root enclosures, $3.14<\pi<22/7$ and a positive Taylor sum for $\log 2<0.694$. Its checks support the analytic derivation. With Python 3.13.5 I obtained

~~~text
Secular upper bound <= 0.998923 < 1
H*(0.424) <= 0.768375 < 0.769
Ordinary derivative sum <= 0.028772 < 0.038
Large column sum <= 0.140562 < 0.15
Column sum for 100 <= S < R/8 <= 0.168362 < 0.18
Column sum for S < 100 <= 0.033580 < 0.034
PASS
~~~

I separately ran `python3 -B check.py` in the proof directory and obtained 96 exact projection comparisons. Those checks use rational sample points and do not assume they solve the node equations.

## Exposition

Two wording details merit care. In projection Lemma 3 the sharper factor $0.81/\sqrt S$ for $S\ge100$ can **replace** the initial choice of $\eta$ in both estimates. The original minimum itself is larger there. The mixed-sum argument makes the replacement correctly. Also, any interpretation in terms of a first failure must explicitly retain the interval $1/4\le t\le1$. A continuation to a parameter in this interval crosses smaller parameters too. Neither point changes the quantitative proposition.

## Addendum for small weights

**Independent verdict — mathematical pass.** I subsequently reviewed `small.md` for $0<t<1/4$. This extends the preceding verdict to **the entire positive path** $0<t\le1$ and removes the earlier qualification on the weight range in the first-failure interpretation. The statement remains a localization theorem for the specified bend. The corner region is still open. The point $t=0$ is the separate starting rule in the continuation argument.

Assume $R\ge2^{24}$ from the outset. This is the size condition needed for $\delta<5.6$ by monotonicity from $t=1$. We have $d=\delta+(1-t)N(N+1)/2>3N^2/8$. All the projection identities are valid for positive $t$. In the scalar bounds the factor $e\zeta K/\delta$ stays bounded by its explicit formula even as $\delta$ tends to zero.

In the second order $Nv=R>1$. To check the first order, assume $Nv\le1$. Then $r\ge1-N^{-2}$ and $1-r\le N^{-2}/(2-N^{-2})$. For every $0\le k\le N$, integration of the derivative bound gives

$$
P_k(r)\ge1-0.501(1+1/N)/2>0.74 .
$$

All terms in the Legendre expansion of $D_n(r)$ are positive. Thus $g(r)/r>0.27N^2$, whereas $|F|/N^2\le1.402/R^{3/2}+21/N^2<0.27$. This contradicts $G=0$. No bound on $r/L$ is used in this step, so the deduction of $Nv>1$ is independent of the terminal norm estimate that needs it.

Now $L\ge(d/N^2)Nv>3/8$ gives both $r/L<4$ and $|\beta|<8$. Completing the square in $t^2+(1-t)^2(Nv)^2/4$ still gives $r/L\le\sqrt{1+4/(Nv)^2}$. These two bounds suffice for both orders in the mixed sums. The coefficient comparisons require only $0<t\le1$. When $r>1/2$, the cancellation uses $vt\le2tr$ and $dv/N\le L$ and the remaining denominator satisfies $T\ge d>(2N-1)/4$. When $r\le1/2$, the positive term in (1) of `heads.md` can be dropped. The negative term costs less than $1.000001\cdot5.600001\cdot32/(9N^2)$ using $v^{-3/2}\le v^{-2}\le4/3$. This yields $B_0>0.90$ throughout the small-weight interval, against the same mixed bound $0.22$.

As a regression I ran these 48 additional rational projection comparisons from the proof directory with Python 3.13.5 and assertions enabled. They use trial shifts $\delta=t$. The proof uses the true spectral shift and does not depend on the trials.

~~~sh
python3 -B - <<'PY'
from fractions import Fraction as F
from itertools import product
from check import test
count = 0
for degree, t, s, r in product(
    [4, 6, 14, 32], [F(1, 2**80), F(1, 32), F(249999, 1000000)],
    [F(1, 30), F(14, 15)], [F(1, 333), F(4, 5)]
):
    test(degree, t, t, s, r)
    count += 1
print("Small-weight rational comparisons", count)
PY
~~~

The output was `Small-weight rational comparisons 48`.
