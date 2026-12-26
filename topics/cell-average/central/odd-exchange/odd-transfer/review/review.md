# Independent review of the odd projection for $n\ge8191$

Agent-assisted mathematical and implementation review, 26 December 2026, [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726).

**Verdict.** The proposed partial theorem passes, subject to the arithmetic assumptions of the earlier [radial certificate](https://github.com/ProgramComputer/open-math-research/blob/bf496b3a8e14533af75083795890c88a8d840292/topics/cell-average/central/explicit/integral/accuracy.md). I found no gap in the new estimates. An independent calculation with integer intervals bounds the exterior cost by $.353944$ and the interior cost by $.179392$. The comparison needs the actual loss in the radial sample log, since the rounded bound $.20$ of the earlier proposition alone would be insufficient. I checked both logged losses and used the existing sample error analysis. I did not regenerate the radial samples. There is no Lean or Rocq verification.

I read the proposal in the four files README.md, ordered.md, exterior.md and comparison.md. The SHA-256 of the reviewed profile.cpp was 72f3221c3feb124d44dd74c29f8ae2bb9f83e3b40854a4c2aab054bec3690da9. The references below to prior proofs are relative to [the central folder at bf496b3](https://github.com/ProgramComputer/open-math-research/tree/bf496b3a8e14533af75083795890c88a8d840292/topics/cell-average/central). I used the earlier corrected even projection review for comparison and checked the changes of index and constants in the odd case.

## 1. Scope and admissible nodes

I checked [Cui, Ding and Wu, arXiv:2212.05045v1, Section 3.6, Lemma 3.20 and (3.47), pp. 16–17](https://arxiv.org/pdf/2212.05045v1#page=16) and [Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20). For ordinary total degree $k=2n,2n+1$ the square root has degree at most $n$. The claim includes equality of the two infima and attainment by a nonzero square. The result under review treats odd $n\ge8191$ and all $-1\le\theta\le1$. It leaves other orders and the broader conjecture outside its scope.

* In path.md, Theorem 1 applies for $n\ge1$ and $t=(1-|\theta|)/(1+|\theta|)$. A failure at $t_\ast>0$ requires an interior real triple at $0<t<t_\ast$, including when $t_\ast=1$. The one-sided rule handles zero. Positivity of the residual on nonnegative tests gives the lower bound $1/((1+|\theta|)z)$, attained by a maximizing square. A vanishing denominator gives infinite objective. Reflection handles the extra odd degree.
* The reduction in odd-exchange/exchange.md, Sections 1–4 applies to $n=2m-1$, $0<t<1$. It needs both row equations and the divided-difference equation. The numerical range in Section 6 of that proof is unnecessary. Its old $N$ is $B_{m-1}=M-N$ here. Reflection and the optional exchange include the exchange of the two polynomial rows.
* In odd-exchange/angular/uniform.md, Proposition 1 gives $S<1024$ and $R<8192$ for $x\ge y\ge0$, with $N=2m$, $S=N\sqrt{1-x^2}$ and $R=N\sqrt{1-y^2}$. At $N\ge8192$ this already gives $x,y>0$. Lemma 2 uses $m\ge4096$ and gives $1\le\sigma\le3$ for the original spectral slope. The column tilt is allowed since $S/N<1/8$.
* Theorem 1 of odd-exchange/oddshift/README.md covers even $N\ge2^{28}$ under the earlier computational assumptions. For $8192\le N\le2^{28}$ I used its algebraic identities and checked the new quantitative bounds separately.

## 2. Endpoint comparison, lower radius and normalization

At $z=M$, $t=1$ the summation by parts in odd-exchange/angular/uniform.md, Lemma 2 adds the positive boundary term $f_{m-1}g_0$ to the interior sum. Both proposed sums are bounded above by that enlarged sum. Indeed their factors decrease in $z$ and increase in the axis weight after bounding $1-t/z$ by one. Use criterion.md, Section 2 with the unrounded integral. The upper bound is below $.643753$ at $m=4096$ and decreases thereafter.

For the new difference estimate I obtained $\Delta f_i=(4i-1)z/((z-wC_i)(z-wC_{i-1}))$. Expanding $f_i$ from $f_0=0$ yields the stated $g_j-g_0$ with no terminal error. Subtracting the shared convolution and then the shared half leaves a difference of nonnegative remainders. Only their maximum is needed. In the bound for $e_i/\Delta f_i$, the excess of $(2i+1)/(4i-1)$ above $1/2$ is $1.5/(4i-1)$, enough to subtract $g_0/\Delta f_i$. The other excess uses $B_i-C_{i-1}=6i$. The product of differences is at most

$$
\frac{z^2}{ij(m+i)^2(m+j)^2}\le\frac{(1+\epsilon+6\epsilon^2)^2}{ij}.
$$

The harmonic estimate costs less than $14.906\epsilon$. Restoring the prefactor $1-t/z$ adds at most $2\epsilon^2$, hence the two endpoint identities give $|V_m/t-1|\le46\epsilon$.

On the modified axis $w_Zr_Z=\sigma(z-t)/((z-1)(V_m/t))$ in original labels. On the plain axis it is $\delta$. This gives $3.02$, $0\le\xi_Z\le3.02\epsilon$ and the stated bounds on $r_X'$ and $\beta$. For the angle test, the inner sum costs $16\cdot1.01^2\cdot2N<34N$ by the positive Legendre expansions. Thus the normalized terminal difference costs at most $68\epsilon$ before replacement. The modified replacement costs at most

$$
\epsilon(46+3.02(1+46E)+6E(1+46E))<50\epsilon .
$$

The plain replacement costs less than $4\epsilon$. For $\alpha\ge1.95/N$ in the first quadrant the Laplace derivative estimate with the extra cosine gives $|S_m|/M\le\sqrt{2}/(N\sin\alpha)<.73$. The value estimate is smaller. At scaled angle $\le1.001$, both quantities exceed $.749$ by the positive expansions. The separation exceeds $122E$. If both angles are below $1.95$, all the Legendre polynomials needed for the original first row are positive, so it cannot vanish. Thus $b>1.001$ and $S>1$.

In odd-exchange/oddshift/projection.md (2) the scalar row tilt may be zero. Use $A_\ast=B_X^\ast r_X'$, $dE_m=B_Y^\ast r_Y'$. Multiplying by $H/(\sigma B_Y^\ast)$ gives the multipliers $t$ and $t\beta$ of the two averaged products. The leading term is $L_0=(F_Y/w_Y)(1-\zeta_Y)/\sigma$. Even the coarse bound $3.02\sqrt5\tan(.063)<.5$ suffices for $\zeta_Y<.5\epsilon$ in the interior. Thus $L_0>.3562(1-E/2)>.356$ in either region.

## 3. Remainder and order restrictions

The transfer argument uses explicit/transfer.md (1), (2), (4) at $0\le x<1$. For radius $c=Nw\ge1$ the proof of explicit/sharpen/mixed.md (2) applies to either parity at every $1\le k\le N$. It uses the two-solution matrix bound from arbitrarily large odd indices and the even energy estimate in axis/finite/tail.md (2). Those steps do not use the restrictions $R\ge512$, $N$ odd or $t\ge1/4$ of the later mixed-sum theorem. Above $kw=1$ the squared transfer norm is at most $k/N+2/c$. Below it the bound is $(10/3)/c$ by contraction from $\lceil1/w\rceil$. Summing the recurrence for the second component divided by the degree gives the logarithmic alternative in $Q$. The even derivative energy estimate gives $.91$ above $kw=1.35$ and the direct derivative estimate gives $.97$ below, including $k=2$.

The scaled gaps in odd-exchange/oddshift/coordinates.md (2) apply for $1\le i,j<m$ and $\delta\le3$. For the shifted denominator on the column take $w_X=1$ to obtain the lower bound $(h+\epsilon)(1+l)/2$. The same argument with $h,l$ exchanged works on the row. In the table in ordered.md this gives $X,X_n,Y$ after using $1/x<1.01$ and keeping $y$ with $E_j$. The top projection is a perpendicular unit direction times a scalar product, giving $\nu(S)$ for the corrected column. The two expressions in odd-exchange/oddshift/projection.md (3)–(4) then give both bounds in $W$. The regular derivative estimate gives $D$, and the ordinary value-plus-derivative formula gives $U$. The angular expansion for $R_i$ uses the maximum of the two nonnegative terms. Factoring the linear terms $4i+1$, $2i-1$ and their partners gives exactly $2\epsilon r$ after division by $\delta$.

The potentially small factor $1-w_Y B_{m-1}/z$ cancels against $d$ before estimation. With $\Gamma=\delta(z-t)/z^2$, the normalized endpoint is

$$
-t\frac{z-t}{z-w_X}\beta\frac{D_0}{B_X^\ast}\frac{f_y}{B_Y^\ast}.
$$

The last step to degree zero in exchange.md (4) keeps the second multiplier equal to one, so the preceding norm at degree one bounds both components. The coefficient including $1/x$ costs less than $1.02$. The single sum costs a prefactor at most $(1+46E)/((1-46E)(1-3.02E))<1.02$. Both inner determinant parts cost at most $3/((1-46E)(1-3.02E))<3.03$. In the second part interchanging indices places $k<j$ on the inner derivative and cancels the factor $1/y$. The first part has $k>j$.

I checked the interval replacement with $h=j/m$ on $[(j-1)/(m-1),j/(m-1)]$. The interval length exceeds $1/m$. Both $h,l$ are at least $2^{-27}$. The estimate for $\epsilon K_e$ follows from increasing $\epsilon/(\max(h_0,2\epsilon)+\epsilon)$, with the corresponding formula for $\epsilon J_e$. If both factors occur, the one away from its singular end loses less than $1.001$. This fits the slack from $3.03$ to $3.05$ and from $1.02$ to $3.05\cdot.34$. The five inner integrals use $W/h\le1.17\nu(S)S/l$, $D/h\le.75h$ and $KD/h\le1.5/(1+l)$. In the upper sum the substitution $h_k/h\ge1$ gives the second valid option for the product containing $UW$. Full inclusion of the current panel on each traversal covers every allowed pair, including pairs inside a single panel.

## 4. Exterior telescoping

With zero row tilt the row transfer starts at $(1,0)$. In value coordinates this is $p_N=0$, $p_{N-1}=1/N$. The Legendre difference formula gives the stated $\lambda_j$. I expanded $c_{j+1}g_i/(c_jg_{i-1})$ and obtained the two factors in exterior.md (3). The lower bound for the second factor follows from

$$
\frac{j-.5}{j+1.5}\left(1+\frac1{j+.5}\right)=1-\frac1{j+.5}.
$$

The upper cross term is covered by $2i\le(4i+1)(i-1)$ for $i\ge2$. The signs of both boundary terms and the factor $g_i/g_{i-1}$ in the corrected-column difference agree with the telescoping recurrence.

For $K_\ast=\lceil m/R\rceil$, $1/R\le K_\ast/m<.0043$. The boundary $J=m-K_\ast$ has $c_J<1.252$, and $c_J\tau(R)/\sqrt{J/m}<1.27$. The initial contribution uses $c_1<2.51$ and $2\cdot2.51\cdot1.003\cdot1.17/(1-2E)<6.1$. For $i<K_\ast$ the grid uses right endpoints of the two decreasing tail majorants on $0<l<1/R$, also valid for an empty tail. For $j<J$ one has $i\ge2$ and $1/(4i-2)\le.667e_l$. The entire corresponding panel interval for the index lies in $R(1-u_0)>1$. This justifies the skip test for the first mixed term alone. The second mixed term is included everywhere.

## 5. Interior transfer and quadrature

The integral in explicit/limitgap/README.md (1)–(2) uses $1\le b\le a\le513$ and either order on the diagonal. The first order is the reversed exchange with $(w_X,w_Y)=(t,1)$ and the second the original exchange with $(1,t)$. I used the symmetric step argument of explicit/limitgap/transfer.md, Lemma 1, with new constants. Its old numerical conclusion assumed $N\ge2^{20}$ and odd $N$.

1. For $\alpha=c\epsilon<.063$, $N\sin\alpha/c>.9993$. The transfer from $k$ to $j$ gives $(j\alpha+3.36)/(k\alpha)$ for the squared norm using $(10/3)/.9993<3.36$. If the contraction threshold exceeds $k$, contraction alone suffices. For the regular norm, $\tau(N\sin\alpha)^2/\tau(c)^2\le1/.9986$. The continuum bounds follow by limits for $c>1$ and continuity at $c=1$.
2. The conjugated step has both unsigned quadratic coefficients equal to the midpoint of $[(j-1)/(2j),1/2]$. The total allowance is valid since $1/4+.063/(6(1-.063/4))<.261$. The first row has zero linear error at $j=1$. For $k\ge2$ the remaining linear sum from $N$ to $k$ costs at most $\alpha/(6k)$. The two half rotations cost $\alpha T(c,k\epsilon)$. For the regular row to zero the cost is $(\alpha/2+\alpha^2/8)d$. Splitting the weighted linear sum at $j=16$ gives less than $.369$. The weighted quadratic factor is at most $\sqrt{1.41^2+.063+3.36}<2.8$. The logarithm is bounded in the product $\epsilon(1+\log N)$.
3. The terminal perturbation of the vector before inversion is at most $A(c)$ times its limiting norm. The norm can only increase. Weighted inversion and the two unit-direction changes give $d_R,d_C,d_{E0},d_E$ in comparison.md. The $D$ error uses $\alpha/\tan\alpha$ on the finite regular second component. There is no horizontal shift by one degree here.
4. In $Z_i^N$ the finite second coefficient uses $\tan(b\epsilon)/(b\epsilon)$ times $P_c/P_-$. Its relative change is at most $.34(b\epsilon)^2+\epsilon\mathcal K$ by $1-P_c/P_-=w_X l\epsilon/P_-$. The height coefficient loses at most $2e_h$ relatively. In $Y_i^N$, compare first to $(K/P_-)Y$ so that only the combined $Y$ incurs the $2e_h$ loss. For the short-cell alternative the two gap errors are at most $3.01\epsilon$ and $1.01\epsilon$ in absolute value, even at $p=m$. The transfer at $l_p\ge l$ uses $P(b,l)$ and the full $d_{E0}$. The rotation and movement costs together are at most $3b\epsilon n_b$. These checks give both discrepancies in Lemma 5 and the logarithmic alternative follows directly from the two column sums.
5. The relative coefficient error is bounded by $6\epsilon+2.01e_h+1.01e_l$ and $1.51$ using $e_h,e_l\le1/2$. The coefficient discrepancy multiplies the continuous products. In the first product use the finite height for $d_Y$ and the continuous column for $d_R$. In the second use $Z_n$ for the finite column and $d$ for the continuous derivative. This also leaves the correct factor $(d+d_D)Z_n$ for the change in $\beta$. For quadrature the derivatives with respect to $l$ are

$$
Z_C'=-b^2H_C/l+w_X b Q_C/K+w_X^2 lH_C/K^2,\qquad
Y'=-b H_E/l+w_XlY/K .
$$

These give the derivative expression after weighting. The code uses the slightly larger $q_a=\min(T(a,h),\tau(a)\sqrt h)$ in this expression, which suffices. On either half of the cell the integrated error is bounded by $\epsilon$ times the integral of the absolute derivative. The center enclosures follow from $h,l\ge2\epsilon$ and $|x_0-h|\le\epsilon$. The cells fill $[\epsilon,1-\epsilon]$. The omitted left end uses $Eb\tau(b)/(2\sqrt{1-E})+1/(2-E)<.56$. On the right the average of $\log(1/l)$ on $(0,E)$ is $1+13\log 2<10.8$.

## 6. Implementation and reproduction

In profile.cpp all operands used as divisors have positive lower endpoints. The guard and inflation on the nonnegative intervals cover roundoff under the stated binary64 assumptions. The logarithm uses only an upper bound. The geometric tail starts at degree 13. The dyadic integration panels traverse the left half in increasing order and the reflected half in increasing order after reversal of the local panel index. The end panels enter the ordered calculation and exterior only. The angular subdivisions cover the four stated rectangles up to omission of boxes disjoint from the sorted domain. The exterior mask has an explicit tolerance. The conversion to radii for the interior remainder uses the already established lower bound one.

I separately implemented the analytic majorants in [integer.cpp](integer.cpp). Nonnegative intervals have unit $2^{-64}$ and checked 256-bit integer operations. All decimal constants are read as rational numbers. The square root verifies both inequalities defining the integer floor. For $z\in[1/2,1]$ the logarithm uses $2\thinspace \mathrm{arctanh}((1-z)/(1+z))$ with a geometric upper bound on the tail from degree 17. The implementation uses geometric splitting of the angle intervals, trims the domain against the diagonal and sums whole panels in both directions. The different accepted boxes give different maximum costs. This checks the new estimates independently of binary64 roundoff.

The [rational checks](rational.py) include the scalar margins and 100 tests at $m=2,3,4,7,11$, five weights, both exchanges and both row tilts. They use the polynomial recurrence, ordinary projected moments and a prescribed slope $13/5$. The constant moment is recovered using a Legendre value checked to be nonzero in the examples. The determinant comparison retains the two residuals away from a joint node. In the zero-tilt case all possible telescope cutoffs are tested. These are algebra checks at sample points. The uniform theorem uses the analytic bounds.

Use Python 3.10 or later, Clang with C++20 and Boost headers. I used Python 3.13.5, Apple Clang 21.0.0 and Boost 1.88.0 on arm64 macOS. Run from the directory containing this review and its two checkers. Set the Boost include search path if necessary. In a checkout with this review one level below the proposal use

~~~sh
central="$(git rev-parse --show-toplevel)/topics/cell-average/central"
log="$central/explicit/integral/samples.txt"
python3 -B ../../../explicit/integral/review/check.py "$log"
python3 -B "$central/odd-exchange/oddshift/review/moments.py"
python3 -B rational.py "$log"
clang++ -std=c++20 -O3 -Wall -Wextra -ffp-contract=off ../profile.cpp -o profile
./profile
clang++ -std=c++20 -O3 -Wall -Wextra integer.cpp -o integer
./integer
~~~

The prior moment test passed 96 cases. The prior log check passed 679 slices per order with losses $.13326868894515587$ and $.03544577957149927$. The rational checker confirmed both were below $.134$. I obtained the following results from the proposed and independent programs, respectively.

~~~text
exterior calls 124 accepted 62 worst 0.35289954
interior calls 474 accepted 190 worst 0.179482814

exterior calls 116 accepted 59 bound 6529096413210294665/18446744073709551616
interior calls 444 accepted 223 bound 3309183677840444130/18446744073709551616
~~~

A second run of profile.cpp with the additional flags below gave identical results and no sanitizer diagnostics.

~~~sh
-Wconversion -fsanitize=undefined,float-divide-by-zero,unsigned-integer-overflow -fno-sanitize-recover=all
~~~

The logarithmic interpolation, arithmetic and sample error allowances of explicit/integral/radial.md, Section 4 give a total loss below $.134+.032+.0001+.0041+.004=.1742$. Thus even using the proposal's looser roundings gives a positive margin $.356-.175-.1796=.0014$ on the interior and $.356-.3541=.0019$ on the exterior. The cubic lower bound on sine gives $N\sin(250/N)>249$ and $N\sin(513/N)>512$. Since $S\le b$, the four rectangles leave no admissible point uncovered.

## 7. Readability

The three-part outline explains the purpose of the normalization, order restriction and discrete telescope. The main reading difficulty is switching from angle to radius and between the two exchange conventions. The proof distinguishes the arguments of the two code routines. For a standalone presentation I recommend repeating the weight pairs next to the normalization and displaying the mapping from the old $N$ to $M-N$. The sign of the index inequality in each part of the inner determinant and the small denominator cancellation deserve the explicit treatment they receive here.
