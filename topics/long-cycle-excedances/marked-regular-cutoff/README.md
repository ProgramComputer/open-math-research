# Consecutive interlacing at large cutoff or large lower size

Let $8\le k\le n$. If $k\ge223$ or $n\ge3996$, the strict-excedance polynomials of permutations with minimum cycle length $k$ at sizes $n$ and $n+1$ have a simple common zero at the origin. All their other roots are simple and negative. They strictly alternate, with both outside roots in the successor row. [Original conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjLongCycleExcedances) · [Proof by ranges](OriginalOuterOccupation.lean) · [All-cutoff argument](../all-cutoffs/README.md)

**Formal verification**　🟨 Partial · Lean 4 for the all-cutoff conjecture. Lean checks the entire outer range above, including the translation to literal permutation sums and complete linear factorizations. The remaining rectangle for this step has $8\le k\le222$ and $k\le n\le3995$. [Verification record](occupation.md#outer-range-verification) · [Tracking issue](https://github.com/ProgramComputer/open-math-research/issues/4)

The argument splits at $n=2k$, $3k-1$, $4k$, $18k$, $20k$ and the large-size threshold. The [occupation estimate](occupation.md) bounds the contributions of nonprincipal poles by keeping track of the degrees used in each product. Fourteen closed bands cover the central region once $k\ge223$. If $n\ge3996$ and $n\lt18k$, then $k\gt222$ as well.

## Earlier determinant estimate

The estimate below treats $n\ge600$ and $4k\le n\le6k$. An independent agent checked the marked-factor argument, both pole tails and the two original row sizes. Its separate fixed-point calculation reproduced both bounds. The Lean proof of the outer theorem uses the degree-dependent occupation estimate. [Independent review](https://github.com/ProgramComputer/open-math-research/pull/413#pullrequestreview-6159623895) · [Separate calculation](review.py)

## Statement and existing identity

Put $S=\sin\theta$, $C=\cos\theta$, $R=\pi/S$, $t=-\exp(-RC)$, and $F_m=R^m E_{m,k}(t)/(m!(1-t)^m)$. Suppose $S>0$, $C\ge0$ and $nS^2\ge6/5$. The proposed bound is

$$
\frac{k}{S}\bigl(\sin((n+1)\theta) F_n-\sin(n\theta)F_{n+1}\bigr)>85587/10^6.
$$

In a finite symmetric set of odd poles containing $\pm1$, write $w_p=C+ipS$ and $\rho_p=1/|w_p|$. Write $d_s$ for the probability of the original minimum-cycle condition and $b_s$ for the successive differences of the cutoff weights (zero below $k$). For distinguished pole $a$, the product over $p\ne a$ has constant coefficient one. Each of its primitive factors has zero coefficients below $k$ and degree-$s$ coefficient of magnitude $|b_s|\rho_p^{s-1}/(S|p-a|)$. Let $c_{a,t}$ denote its degree-$t$ product coefficient. The finite determinant is the sum of value terms minus jump terms. Its principal degree-zero value is $2kd_n>1.094$. At a residual old degree $r=n-t\ge k$, the absolute normalized value factor is at most $kd_r |a|\rho_a^{r+1}$. Indeed, with $\alpha=n\theta$ the numerator $w_a\sin(\alpha+\theta)-\sin\alpha$ equals $S(\cos(\alpha+\theta)+ia\sin(\alpha+\theta))$. The jump factor at $s=n+1-t\ge k$ is at most $k|b_s|\rho_a^s/S$. These are the factors multiplying $|c_{a,t}|$. [Exact finite split](../lean/paired-profile/ActualWindowParts.lean) · [Principal pair](../lean/paired-profile/ActualPrincipalPair.lean) · [Original probability bounds](../lean/probability-bands/RepositoryProbabilityBands.lean) · [Original-row limit](../lean/paired-profile/RepositoryFourErrorDeterminant.lean)

## Isolating the cutoff jump

Set $A=kS$ and $J_a=\sum_{p\ne a}\rho_p^{k-1}/|p-a|$. The jump at $s=k$ has $kb_k=1$ and must be bounded at the fixed product degree $t=n+1-k$. Expand this coefficient by the chosen primitive factors. In a term having a degree greater than $k$, mark one such factor. After fixing all other degrees its degree is determined by $t$. For $s>k$ the original recurrence gives $s|b_s|=|d_{s-k}-d_{s-1}|\le1/k$, hence $k^2|b_s|\le1$. After multiplication by the outside factor $1/S$, summing the possible marked factors costs at most $J_a/A^2$ times an upper bound for the other coefficient masses. Summing over every possible mark counts each such term at least once. All these inequalities use absolute coefficients.

The remaining terms have only factors of degree $k$. They vanish unless $t=hk$. Distinct poles give an elementary symmetric function bounded by $(J_a/A)^h/h!$. If $Lk\le n\le Xk$ with integer endpoints, then $L-1\le h\le X$. Also $1/(AS)\le X/(6/5)$. Thus their cost at $a$, including the outside factor, is at most

$$
\rho_a^k\max_{L-1\le h\le X}\frac{XJ_a}{6/5}\frac{(J_a/A)^{h-1}}{h!}.
$$

## Computing the other masses

Use $(L,X)=(4,5)$ or $(5,6)$ and put $K=\lceil600/X\rceil$, so $k\ge K\ge100$. The code rounds $A_0=\sqrt{(6/5)K/X}$ down on the $10^{-12}$ grid. This gives $A\ge A_0$. If $m\ge32$ and $m\ge gk$, Bernoulli's inequality gives

$$
\rho_p^m\le W(p,g)=\left(1+\frac{(p^2-1)(6/5)g}{32X}\right)^{-16}.
$$

For $m=n$ the argument $g=X$ is also valid directly from $nS^2\ge6/5$. All ordinary powers used in the comparison have $m\ge k-1\ge99$.

Label a selected degree $s$ by $b=\lceil s/k\rceil$. At $b=1$ the sole mass is $k|b_k|=1$. In the next bin $d_s=1/s$ up through $2k-1$. Telescoping the absolute decreases from $k+1$ through $2k-1$ costs $1-k/(2k-1)<1/2$ after scaling by $k$. The remaining jump at $2k$ costs at most $1/k$ by the regular bound. For $b\ge3$ the factorial bound yields total scaled mass at most $1/(2(b-1)!)$, since each bin has $k$ degrees. Call these three upper bounds $v_b$. For one retained pole $p\ne a$ put its coefficient bound at bin $b$ equal to

$$
\frac{v_b W(p,\max(1,b-1)-1/K)}{A_0 |p-a|}.
$$

Give the empty choice weight one and multiply these polynomials, retaining bins through $2X$. All coefficients are nonnegative. In a product bin $b$ with total degree $t$, $t\le kb\le2t$. Bins with $b>2(X-1+1/K)$ cannot contribute to $t\le n+1-k$. When $r=n-t\ge k$ put $g=\max(1,L-b)$, so $r\ge gk$. Bound $kd_r$ by one for $g=1$ and by $4/7$ otherwise. Bound $k^2|b_{r+1}|$ by one for $g=1$ and by $1/(2g!)$ otherwise. The latter uses $r+1>gk$ and monotonicity of the factorial bounds in subsequent blocks. The empty product bin uses $W(a,X)$, while other bins use $W(a,g)$. At the principal pair the positive-degree value has modulus at most $kd_r$ per unit product mass. The regular jump costs at most $k^2|b_{r+1}|W(a,g)/A_0$. For the marked cutoff term, all degrees of the remaining factors together have bin at most $2X$, since their total degree is bounded by $n+1-k\le Xk$. [Factorial jump bounds](../lean/paired-profile/CycleNumeratorVariation.lean)

## Bounding the omitted poles

Retain the odd poles of modulus below $P=33$. Take $g_0=1-1/K$. For $p\ge P$ the kernel satisfies $W(p,g_0)\le(P/p)^{16}W(P,g_0)$. This follows from $(p-P)(cPp-(1-c))\ge0$ for $c=(6/5)g_0/(32X)$. For $p=P+2j$, $p(P/p)^{16}\le P^3/((j+1)(j+2))$. Consequently $T=2P^3W(P,g_0)$ bounds the omitted signed lattice even with the extra weight $|p|$. It also dominates the tails of all the larger exponents above.

At any pole, $J_a\le J_*=(\sum_{|p|<P}W(p,g_0)+T)/2$, since distinct odd poles differ by at least two. The normalized absolute probability-difference mass through every degree is at most $e<11/4$. This follows by summing the atom and consecutive factorial block bounds, or by using the sharper second-bin estimate above. Hence the mass of the product is at most $F_*=\exp((11/4)J_*/A_0)$. Factors at omitted poles have total primitive mass at most $\delta=(11/4)T/(2A_0)$. For a retained distinguished pole, the combined mass of terms choosing any omitted pole is at most $F_*\delta/(1-\delta)$. For an omitted distinguished pole use the full uniform bounds, then sum its radial kernel by $T$. The checker uses $\exp(y)\le(1-y/16)^{-16}$ for $0\le y<16$. It rounds all positive kernel and convolution entries upward.

Subtracting the five costs from $1.094$ gives the following floors and ceilings, in millionths. Each margin comes from the unrounded total before the five costs are individually displayed.

| Aspect | Principal deficit | Far value | Regular jump | Marked cutoff | All-cutoff terms | Margin floor |
|---|---:|---:|---:|---:|---:|---:|
| $[4,5]$ | 382294 | 343780 | 53984 | 110171 | 40907 | 162865 |
| $[5,6]$ | 470691 | 303024 | 35954 | 194185 | 4561 | 85587 |

The lower bounds are uniform in the finite pole window. The original-row limit preserves the rational bound prior to its final downward rounding, which proves the stated strict inequality by the original-row limit theorem. Run the following in this folder with standard Python 3. [Exact checker](check.py)

~~~sh
python3 -B check.py
~~~
