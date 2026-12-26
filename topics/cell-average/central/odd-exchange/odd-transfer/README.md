# An ordered integral estimate for odd half degrees

Partial theorem for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726), 26 December 2026. ProgramComputer with OpenAI Codex. An [independent agent-assisted review](review/review.md) checked the argument and reproduced the new estimates with integer intervals. No Lean or Rocq verification.

**Theorem 1.** For odd $n\ge8191$, both ordinary total degrees $k=2n,2n+1$, and all directional weights $-1\le\theta\le1$, a square attains the optimum of [Cui, Ding and Wu, arXiv:2212.05045v1, Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20). We assume the arithmetic conditions of Section 4 and of the [radial certificate](../../explicit/integral/radial.md).

The [earlier odd estimate](../oddshift/README.md) proves this for $n\ge 2^{28}-1$. We reduce the cutoff by a factor of $32768$ in $N=n+1$. This still leaves intermediate orders. The proof uses the same continuation and tilted projections. Its new estimates have three purposes.

* Normalizing by the row before estimating the determinant retains a lower bound supplied directly by the secular equation. A finite difference identity relates the two endpoint coefficients without any comparison with their limiting integrals.
* To estimate the two-index remainder we represent each summation index by an interval. Ordered pairs give ordered intervals. This lets us bound each inner sum by a running integral, keeping the correct side of every possible endpoint singularity.
* At large angles we telescope the discrete derivative directly. We compare only the remaining region with the radial integral. We use the symmetric transfer and centered-cell estimates developed for even orders, with the shifts dictated by the odd projection.

## 1. The finite coefficient comparison

Use the notation of [oddshift](../oddshift/README.md). Thus $N=2m$, $M=N(N+1)/2$, $z=M+\delta$, $\delta=t\sigma$ and $0<t<1$. We write $\epsilon=1/N$, $E=1/8192$ and assume $8192\le N\le2^{28}$. In the original order write $\Sigma_1,\Sigma_2$ for the sums in [the two endpoint coefficients](../oddshift/coordinates.md). Then

$$
\frac1\sigma=\frac{z-t}{M}(1-\Sigma_1),\qquad
\frac{V_m}{t}=\sigma\left(\frac{z-t}{z-1}-\Sigma_2\right).
$$

By [angular Lemma 2](../angular/uniform.md#1-coefficients-and-choice-of-projection), $1\le\sigma\le3$. In fact $\Sigma_1,\Sigma_2<.6438$. In the scalar estimate used there, retain $1/3+(4/9)\log2$ before rounding it up to $.65$ in [the criterion](../../criterion.md#2-two-scalar-bounds). Both sums are bounded by

$$
\frac{1/3+(4/9)\log 2+(1+1/(2m))(1+\log m)/m}{1-1/(2m)}<.6438
$$

at $m\ge4096$. Use $\log2<.693148$. Thus both $1/\sigma$ and $V_m/(t\sigma)$ exceed $.3562$.

**Lemma 2.** In the original order $|V_m/t-1|\le46\epsilon$.

**Proof.** For an axis weight $w$ set $f_i=C_i/(z-w C_i)$, $g_i=B_i/(z-w B_i)$ and $e_i=g_i-f_i-g_0$. Write $\Delta$ for the backward difference and display the axis weight in parentheses. All sums in this paragraph have $i,j>0$ and $i+j=m$. Expanding $f_i$ in differences and changing the order of summation gives

$$
\begin{aligned}
\Sigma_1/t &=\sum f_i(1)\Delta g_j(t)=\sum\Delta f_i(1)(g_j(t)-g_0(t)),\\
\Sigma_2/(t(1-t/z)) &=\sum f_j(t)\Delta g_i(1)=\sum\Delta f_j(t)(g_i(1)-g_0(1)).
\end{aligned}
$$

The terms with $f_j(t)$ in place of $g_j(t)-g_0(t)$ and $f_i(1)$ in place of $g_i(1)-g_0(1)$ agree by the same rearrangement. Also

$$
\frac12\le
\frac{e_i}{\Delta f_i}
=\frac{2i+1}{4i-1}\frac{z-w C_{i-1}}{z-w B_i}
-\frac{g_0}{\Delta f_i}
\le\frac12+\frac1{2i}+\frac2{j-1/2}.
$$

Indeed $g_0/\Delta f_i\le1.001/(4i-1)$. For the upper bound use $B_i-C_{i-1}=6i$, $M-B_i=(2j-1)(m+i+1)$ and $3i(2i+1)\le2(4i-1)(m+i+1)$. Furthermore $\Delta f_i(1)\Delta f_j(t)\le1.001/(ij)$ by $M-C_i=j(2m+2i+1)$, $(m+i)(m+j)\ge2m^2$ and $z\le M+3$. After subtracting the shared half, either sign of the difference of the two sums is bounded by

$$
1.001\sum \frac{1/(2i)+4/j}{ij}
\le\frac{1.001\cdot4.5}m\left(1.65+\frac{2(1+\log m)}m\right)<15\epsilon .
$$

Here $1/(i^2j)=(1/i^2+1/(ij))/m$. Thus $|\Sigma_1-\Sigma_2|\le15.01\epsilon$, including the change of factor $1-t/z$. The two coefficient formulas now prove the claim since $0\le(z-t)/M-1\le6\epsilon^2$ and $0\le(z-t)/(z-1)-1\le 2.01\epsilon^2$. $\square$

## 2. Angles and normalization

At a hypothetical triple order the coordinates so $x\ge y$ as in [the exchange proof](../exchange.md). Set

$$
x=\cos(b/N),\quad y=\cos(a/N),\quad u=\sin(b/N),\quad v=\sin(a/N),
\qquad S=Nu,\quad R=Nv.
$$

Thus $a\ge b$, $R\ge S$, and [angular localization](../angular/uniform.md) gives $R<8192$, $S<1024$. Both coordinates are positive. Write $w_X,w_Y$ for the column and row weights, so $w_X w_Y=t$. The original exchange uses $(w_X,w_Y)=(1,t)$ and the reversed exchange uses $(t,1)$. On the diagonal either choice works. The symbol $N$ of the exchange proof denotes $B_{m-1}=M-N$ here. Throughout this estimate $N=2m$ is the top Legendre index.

Use $D_Z,F_Z,r_Z,\xi_Z$ of [the two terminal coefficients](../oddshift/coordinates.md#2-a-lower-bound-for-both-angles), with $Z=X,Y$. Put $r_Z'=(F_Z/w_Z)(1-\xi_Z)$. Lemma 2 and $w_Zr_Z\le3.02$ give

$$
0\le\xi_Z\le3.02\epsilon,\qquad
|\beta-1|\le50\epsilon,\quad \beta=r_Y'/r_X',\qquad
1/r_X'\le1.007 .
$$

Indeed one $F_Z/w_Z$ equals one, the other differs from one by at most $46\epsilon$. In bounding either ratio it suffices to use $(1-46\epsilon)(1-3.02\epsilon)$ in its denominator.

The lower-angle argument of [oddshift Lemma 2](../oddshift/coordinates.md#2-a-lower-bound-for-both-angles) now gives $S>1$. In that proof the interior sum costs at most $34N$ as before. On dividing the terminal quantities by $M$, replacing the plain one by $S_m/M$ changes it by at most $4\epsilon$. Replacing the modified one by $t S_m/M+(1-t)p_m$ costs at most $50\epsilon$. The two replacements therefore differ by at most $122\epsilon$. At scaled angle at most $1.001$ both $S_m/M$ and $p_m$ exceed $.749$ by $1-M(1-\cos(1.001/N))>.749$. At scaled angle at least $1.95$ in the first quadrant both have modulus below $.73$. For the derivative retain the factor $y$ or $x$ multiplying $P_N'$ in that proof, using $\cos^2\alpha(1+\sin^2\alpha)\le1$. Since $.749-.73>122E$, both angles would then be below $1.95$ if either were at most $1.001$. This contradicts positivity of the original first row there, as in the cited proof. Thus $b>1.001$ and $S>1$.

Use the projections in [oddshift, (2)](../oddshift/projection.md). Keep the column tilt everywhere. Use the specified row tilt on the interior, and set the row tilt to zero on the exterior. In the latter case also set $k_Y=\tau_Y=\zeta_Y=0$, $\nu_Y=1$, $B_Y^\ast=w_Y$. These substitutions preserve the terminal formulas since the projection identities allow arbitrary scalar tilts. On the interior $a\le513$, so $0\le\zeta_Y\le3.02\sqrt{1+4/a^2}\thinspace v/(Ny)<.5\epsilon$ by the formula in that proof. Thus

$$
\frac{A_\ast}{B_X^\ast}=r_X',\quad
\frac{dE_m}{B_Y^\ast}=r_Y',\quad
\frac{H}{B_Y^\ast}=\frac{F_Y}{w_Y}(1-\zeta_Y).
$$

Multiply the necessary equation at a triple by $H/(\sigma B_Y^\ast)$. Let $h=2j\epsilon$, $l=2i\epsilon$, $i+j=m$, $1\le i,j<m$, and $\langle g\rangle=2\epsilon\sum_j g_j$. Set $\kappa_j=V_j/(2\epsilon\delta)$ and use the two discrete products $f_{1j},f_{2j}$ from [oddshift's mixed sums](../oddshift/mixed.md#1-the-discrete-integrand), with the chosen row tilt. We obtain

$$
0=L_0+t\langle\kappa_j(f_{1j}+\beta f_{2j})\rangle+\mathcal R_0,
\qquad
L_0=\frac{H}{\sigma B_Y^\ast}>.356,\quad
\mathcal R_0=L_0\mathcal R .
\tag{1}
$$

Here $f_{1j}=(\Theta_j^y/B_Y^\ast) W_i'$ and $f_{2j}=(S_j(y)/N^2)(N^2D_i/B_X^\ast)$. The lower bound follows from Section 1.

## 3. Two regions

We use two overlapping regions. The [ordered estimate](ordered.md) bounds $|\mathcal R_0|$ on both. All costs below include the indicated remainder bound.

* On $249\le R\le512$, $1\le S\le32$ and on $512\le R\le8192$, $1\le S\le1024$, the [discrete telescope](exterior.md) bounds the absolute value of the mixed term in (1). The combined cost is below $.3541$.
* On $1\le b\le32$, $b\le a\le250$ and on $32\le b\le a\le513$, the [centered-cell estimate](comparison.md) bounds the difference of that term from $tI$, where $I$ is the [real radial integral](../../explicit/limitgap/README.md#1-the-radial-integral). The combined cost is below $.1796$.

These sets cover the possible angles since $N\sin(250/N)>249$, $N\sin(513/N)>512$, and $S\le b$. The exterior contradicts (1) directly. For the interior, the [radial sign certificate](../../explicit/integral/radial.md#4-the-test-on-the-samples) gives $tI>-.175$. To see this last margin, the actual [recorded maximum losses](../../explicit/integral/samples.txt) in its formula (3) are below $.134$ in both orders, as the reproduction below checks. The sum $.134+.032+.0001+.0041+.004$ is below $.175$. Consequently $L_0-.1796-.175>0$, again contradicting (1).

This excludes every interior triple. The [same continuation and passage to the two endpoints](../exchange.md#1-from-the-original-question-to-two-even-rows) proves Theorem 1.

## 4. Reproduction and arithmetic

Use Python 3.10 or later, Clang with C++20 and enabled assertions. From this folder run

~~~sh
python3 -B ../../explicit/integral/review/check.py ../../explicit/integral/samples.txt
clang++ -std=c++20 -O3 -ffp-contract=off profile.cpp -o profile
./profile
~~~

The first command checks the consistency of the previous sample log, including 679 slices per order. Confirm that the reported losses are below $.134$ (approximately $.133269$ and $.035446$). The previous [radial sample computation](../../explicit/integral/README.md) and its error assumptions are used as inputs. We did not regenerate those samples here. The last command checks the new envelopes in [profile.cpp](profile.cpp). The output on arm64 macOS was

~~~text
exterior calls 124 accepted 62 worst 0.35289954
interior calls 474 accepted 190 worst 0.179482814
~~~

The code subdivides angular rectangles in integer units of $1/128$, skipping only boxes strictly outside the sorted region. Each accepted box bounds the costs on its full rectangle. In the integral variables it covers $[2^{-28},1-2^{-28}]$ by $[2^{-k},2^{1-k}]$ and their reflections for $2\le k\le28$, each split into 4, 8 or 32 equal panels. It adds both end panels for the ordered estimate and the exterior. All panel boundaries are exactly representable. The centered-cell estimate includes its own analytic end costs. Partly occupied panels can be charged in full because the estimated costs are nonnegative.

Assume IEEE binary64, round to nearest, gradual underflow, correctly rounded basic operations and square roots, no contraction or reassociation. The interval class uses nonnegative endpoints. Each operation and numeric input is inflated at both ends by $1\pm10^{-14}$, covering the two roundings and the conversion of any decimal constants. The guards bound nonzero raw endpoints between $10^{-90}$ and $10^{90}$. Products, quotients and nonzero differences of guarded endpoints are therefore safely normal, including a near cancellation between distinct floating numbers. Subtraction is truncated at zero before inflation. The few direct operations outside this class form exact dyadic panels, halve or double an input, or use the explicit slack in the acceptance thresholds and the exterior mask. For an upper bound on $-\log x$ the code doubles the lower endpoint until $z=2^s x$ lies in $[1/2,1]$. It uses $s\cdot .693148$ and twelve terms in $1-z$ with remaining series at most $2(1-z)^{13}/13$. All uses of this logarithm bound are monotone in its upper bound. The computational estimates do not constitute proof-assistant verification.
