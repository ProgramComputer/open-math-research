# Independent review of the axis exclusion

Agent-assisted open review, 26 December 2026, [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). **Pass for the corrected [axis proposition](axis.md).** No Lean or Rocq verification.

## Claim and correction

I checked the proposition against [Cui, Ding and Wu, Conjecture 3.2, v1, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20) and the [deformation](../deformation.md). For total degree, equal directional weights and $\lfloor k/2\rfloor=2m-1$ with $m\ge2$, the proposition excludes simultaneous real zeros of $A_z,B_z,W_z$ on either axis of $[0,1)^2$ throughout $C_m<z\le\lambda$. The open square remains. This partial result does not settle the conjecture.

**Lemma 2 needed a normalization correction.** The initial argument used $1-b$ in the two contracted equations. Multiplying the divided-difference identity by $a_i$ and summing gives $S_j-\sigma P_{2j}$, where $\sigma=\sum_i a_i$. Only the last coefficient $a_m$ is fixed at one. I requested and verified the corrected equations $F=(\sigma-b)P_{2m}$ and $R=(\sigma-b)V$. The common factor cancels in $\Psi$. No division by it or by $P_{2m}$ is necessary. The estimates and computations are unchanged.

## Mathematical checks

- **Axis reduction.** I derived $A$ from the [kernel](../criterion.md#1-constructing-the-kernel) by multiplying $Q_z(x,0)$ by $\delta(z-1)/z^2$. Differentiating in the first coordinate at zero gives the scale for $H$ using $P_{2i}''(0)=-2C_i P_{2i}(0)$. Positivity of $H$ excludes $s=0$ including the origin. On $t=0$, $s>0$, the change of path in the divided differences is valid in the quotient even at a multiple zero. The resulting test involves $uG$ of degree at most $m-1$. The [origin calculation](../odd.md#1-the-origin) works at $z$ in this interval because $z>C_m$. The term reproducing endpoint evaluation cancels exactly against $\kappa_z p(1,1)=1$. Conversion from $\mu$ to $I$ gives $k_0=1$ and the consecutive differences of $k_j/w_j$ in Lemma 1. Averaging over signs produces the required even part.
- **Transfer and degree.** Integration by parts through index $2i+1$ gives the initial values $1,x$. Orthogonality removes the extra recurrence term thereafter. For $j\ge i$ the product of transfer determinants from $2i$ to $2j$ is $i/j$. Thus the determinant at $2j$ of the two solution columns is $-rP_{2i}'/(2j)$. The upper right entry of the remaining transfer has degree at most $2(m-j)$ in $x,r$, giving the asserted degree bound even for mixed endpoint arrays. For $j<i$ use $F_{ij}=1$.
- **Uniform bounds.** I checked the terminal energy estimates for even and odd Legendre degrees and the split at $r=1/l$ for adjacent differences. The first row and first column of $T_{l+1}T_l-I$ each have norm at most $2r$. These control changes in the two indices separately. The constant contribution $a_m F_{mj}=1$ has zero variation on the required indices. Pairing the remaining coefficients gives the stated $b_\ast$ and the term $rA_1L$ in the bound for $R$.
- **Analytic tail.** The modified [scalar estimate](../criterion.md#2-two-scalar-bounds) is below $2/3$ for the terms before the last at $m=400$ and decreases. This gives $\delta<3$. For $m\ge10000$ I checked the two gap estimates, binomial ratios, monotonic factors and tail constants. Combining the denominators in $|a_i|$ gives $(z-C_j)^2-(z-C_j)-2C_j$, with reciprocal correction below $1.34$. In the second half the comparison for $r_j/(z-B_{j-1})$ needs $i\ge2$ only. The final prefix $T_{m-1}$ is excluded from the $c_j$ error, which is why $3.282$ suffices there. It is included for $d'$, giving $5.743$. Multiplication by the decreasing $g_j$ preserves the prefix variation bounds by decomposition into indicators. These estimates imply the second table row.

## Numerical audit

I inspected [medium.py](medium.py) and [finite.py](finite.py), including the order of the array indices, the endpoint inclusions and the rounding model in Section 6. The proof assumes round-to-nearest binary64 arithmetic and correctly rounded square root.

- **Middle range.** The code bounds $3f(\delta)$ for each coefficient of the form $\delta f(\delta)$. Multiplication by $\delta/3\le1$ then preserves the upper bounds. Replacing the numerator by its reference value and each reciprocal by its endpoint maximum gives the displayed errors. Each $q_j$ enters the later coefficients with total multiplier at most $N$. The aggregate unsigned mass check therefore controls cancellation in both the prefix sums and the variations. The largest products involving $g$ use fewer than $150000$ rounding factors before the sums. With $200000$ factors the relative perturbation of the corresponding positive sum is below $10^{-10}$. Even with unsigned mass $1001$, the allowance $10^{-5}$ per entry covers signed summation and variation. The computed gap required in the code is $0.00005$.
- **Finite range.** The scalar cap uses exact comparisons. I treated the resulting tenths, interpolation nodes and interval lengths as exact rationals, including their conversion to binary64 in the coefficient error budget. The second derivative estimate for $\delta f$ follows from $0\le\delta f''\le4|f'|$. The total multipliers on $q_j$ errors are $N-B_j$ in $k$ and $g_j B_j$ in $h$. The mixed Bernstein coefficient uses both cross terms. The alternating signs force all $m-1$ positive roots beyond the first angle, since the odd polynomial already has a root at zero. The angular interpolation error is at most $\pi^2/(8k^2)$ times the true supremum, so the larger sample-based allowance in the script suffices.
- **Propagation of errors.** I requested and verified two clarifications in Section 6. The subtraction in $(M+\delta)-1$ amplifies preceding relative error by at most $10/9$. At a fixed rounded angle the Taylor evaluation needs at most 53 rounding factors for any monomial. The separate angle perturbation contributes less than $2\cdot10^{-15}$ by the Lipschitz bound. The total trigonometric error is below $10^{-13}$. The matrix error bound $3\cdot10^{-12}$ propagated through 399 contractions contributes less than $2\cdot10^{-9}$ per unit of injected mass. The endpoint coefficient errors below $10^{-8}$ and the bound of 7 on injected mass leave the state error below $10^{-7}$. Even the derivative sum magnifies this by at most $2m\cdot7<5600$. The bilinear expressions use masses at most 7 and 11. The $0.01$ allowance per reported margin covers these errors and the interpolation arithmetic, leaving all three margins positive.

## Reproduction and independent checks

I used Python 3.13.5, NumPy 2.5.5 and assertions enabled. The [additional checks](axis-review.py) also require SymPy 1.14.0. Run in this directory.

~~~sh
python3 -B finite.py
python3 -B medium.py
python3 -B axis-review.py
~~~

The first two commands reproduced the reported three minima and ten maxima.

~~~text
PASS [1.5443093  0.26157449 0.04555158]
PASS [0.67534547 0.11758476 0.10444128 5.59663584 0.1571638  0.42832785
 0.09640099 0.01176685 0.21589241 0.10007498]
~~~

The third command passed three further checks.

1. At $z=M+1/2$ for $2\le m\le8$, exact rational polynomials recover the normalizations of $A,H$, verify the density $V$ on all required monomials and check the corrected contraction formulas modulo $A$.
2. For each row of the table, six rational intervals with endpoints $0,.01,.10,.25,.50,.75,1$ suffice. Rounding square roots upwards in units of $10^{-3}$ gives lower margins for $VF-|P_{2m}R|$ of $30579/1250000$ and $18742119/62500000$ respectively.
3. I compared all 856 parameter subintervals using the same endpoint coefficient data and an independent evaluation. It uses library trigonometry, the scalar Legendre recurrence and reverse matrix products. For $j<i$ it accumulates the determinant directly. For $j\ge i$ it uses the determinant at $2j$ computed above. The largest absolute differences were below $4.2\cdot10^{-9}$ for $rA$, $10^{-12}$ for $H$ and $10^{-11}$ for the four endpoint combinations of $\Psi$. This last comparison checks implementation consistency. The rigorous arithmetic allowances refer to the original scripts.
