# Independent review of the sharper even localization

Agent-assisted mathematical and readability review, 26 December 2026. **Pass** for the [localization proposition](../README.md). No Lean or Rocq verification.

I checked the estimates in the proposition, [mixed sums](../mixed.md) and [horizontal band](../horizontal.md) against the [projection](../../projection.md), [transfer formulas](../../transfer.md), secular equation and effective choice of the bend. I used the earlier projection identity at common nodes as an input. For even half degree, $1/4\le t\le1$ and $0<s,r<1$, the argument excludes a triple when $r>1/2$ and either radius is at least 512, or when $r\le1/2$ and $Nv\ge8192$. The implication for $N\ge9460$ follows since $9460\sqrt3/2>8192$. This leaves the bounded region open. It does not prove Cui, Ding and Wu's Conjecture 3.2.

## Checks of the argument

1. The two endpoint terms of the secular sum are bounded using $d\ge1$ and $\delta\ge t$. The latter also gives $\delta(z-t)\ge t(4m+1)$ in the upper endpoint estimate. The interior estimate holds at the actual $z$ by using $C_m$ in the denominators and $C_m+6$ in the numerator. Both lower bounds on $(1+\rho)/\delta$ survive the stated rounding.
2. For a fixed sine $w>0$, differentiation of $p_k=Y/\sqrt w$ gives $wp_k'/k=-(Y'-Y\cot\theta/2)/(k\sqrt w)$. The energy bound for every unit projection therefore gives the required joint norm estimate in the odd-degree limit. The determinant then gives the inverse norm since the two singular values have product $2kw/\pi$. The separate derivative estimates overlap at $kw=1.35$.
3. The column recurrence follows by cancelling the two consecutive derivatives in $W_{j-1}-(T_j/T_{j-1})W_j$. The residual involves the state at $2j-1$. For the refined second order with $S\ge1$, the terminal norm after scaling by $b_0/(N\eta)$ is at most $|P|$. Thus each explicit upper bound for $V_j$ can retain this factor once. The row estimates retain $r/L$. When $P=0$, the terminal column vanishes and $S_1=0$.
4. In the row difference, the coefficient of $p_{2i+2}$ is $c_{i+1}Y_{j-1}-c_iY_j$. Substituting the column recurrence gives exactly the two interior costs in the proof. I checked the ratio bounds, including $j=2$, and both ends of the truncated sum. The cutoff has $m/K\le R$ and $K-1<N/(2R)$. The latter gives $m/(m-K+1)<1.002$. The terminal boundary and omitted tail both use the improved column bound since $m-K>m/2$. For the first sum in (8), the two omitted half intervals save more than the extra term with $1/j$ costs at $m=256$, and the comparison improves thereafter. The other estimates yield (7) and (9) with the stated constants.
5. Above the horizontal band I checked the signs by substituting $H(1)=sp-u^2 Z_N(s)$ before bounding any summand. In the first order the last-column bracket is $T(1-D)$, leaving the coefficient $l\beta D$ on $u^2 Z_N(s)$. At $S<16$ the cancellation uses $J(1)=r^2\beta-rv^2\gamma$ with the shift held fixed under differentiation. The error multiplied by $e\zeta K u^2/\delta$ has coefficient $b-(1+h/3)v^2+hv^4$. The remaining cost is below $.011$. All four lower bounds on $B_0/\delta$ exceed $.300$.
6. On the horizontal band the assumed phase bound forces $Nr\le2.31$. I checked the two errors on the right of the node equation against $2$ and $19$, the transfer of the cosine error to the integral, and the sine and cosine lower bounds at $2.31$. The resulting contradiction gives $x\ge.409\rho$ in the remaining range. The refined mixed cost combines with the leading loss using $P^2+Z^2\le1$. For $\rho\ge1/2$ the square-root loss decreases with $h_0^2$, and the stated lower bound along $x=.409\rho$ decreases with $\rho$. At $\rho=1$ it exceeds $.208$, while $|S_2|<.192$.

## Reproduction and arithmetic

Use Python 3.8 or newer with assertions enabled. I used Python 3.13.5. No packages are required. From the directory containing this review run

~~~sh
python3 -B ../check.py
python3 -B checks.py
~~~

The supplied checker passed all six rows. The [independent checker](checks.py) uses rational arithmetic, square roots rounded up to the next multiple of $2^{-36}$, and a separate interval mesh with successive endpoint ratio at most $385/384$ above one. It encloses $\pi$ by Machin's identity and bounds $\log 2$ using the exponential series. For fixed $S$, each term after division by $R$ decreases with $R$ in the required range. To cover the unbounded part $S\ge aR_0$ with $S\le aR$, the checker uses $R=S/a$ and discards the logarithmic alternatives before evaluating at $S=aR_0$. The retained terms after normalization are nonincreasing there.

In table order the combined upper bounds rounded up to millionths were $.271619$, $.168293$, $.298310$, $.040413$, $.064901$ and $.072269$. The separate bounds in the fifth row were $.031198$ and $.033710$. The checker also verifies the numerical margins of the scalar, leading-term and phase estimates. Its final line is `PASS`. The analytic reductions and monotonicity arguments were checked on paper.

## Readability

The order convention and splitting of the two losses explain why one needs a sharper result near the horizontal axis. Two details in the draft deserved clarification. For column radius $S<1$ the first transfer bound follows directly by contraction. For $S\ge1$ the factor $|P|$ belongs in the majorant for $V_j$ and is counted only once in the resulting bound for $E_j$. Neither observation changes the estimates or scope.

**Response.** Both points are now explicit in Sections 1 and 2 of the mixed estimates.
