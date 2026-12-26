# Independent review of the scalar objective-gap argument

25 December 2026. Agent-assisted mathematical and readability review for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693). I checked the draft of [oned.md](oned.md) (SHA-256 `52e6301dd76bc1433730a72ddf3f8eab2714bd25a34ad0b7d1ca2f280a4a5d0f`) by hand. I did not rely on the enumeration code or check the reported regression counts. There is no Lean or Rocq claim.

**Verdict.** The proof establishes the proposed scalar result at every finite horizon with $0<h_i\le2$. It also excludes every convex combination of maximizing scalar data as an obstruction when the unrestricted worst gap exceeds the benchmark. I found no gap in the recurrence, the strict comparisons or the passage to a single fixed average. The description of function scaling in the opening section needs the clarification below. The unrestricted converse remains open.

## Claim and scope

[Anonymous, *When averaging beats the last gradient iterate*, v0.1.0-candidate, 20 December 2026](https://doi.org/10.5281/zenodo.25459872), §2 and Table 2, p. 4, uses fixed nonnegative weights of sum one on the unmodified gradient descent iterates. With unit smoothness and starting radius, the gap score is twice the objective gap. Thus $2U_1$, $2U$ and $2B$ here correspond to the paper's $W_1(e_N)$, $W_\infty(e_N)$ and $H(\sum_i h_i)$ for the gap. The paper's [§15, Conjecture 1, p. 19](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19) ranges over all positive schedules and both metrics in unrestricted dimension. It also lists the scalar gap variant as open for $N\ge3$. Theorem 1 already reports the one- and two-step cases. This review addresses the scalar gap proof with the step cap and its consequence for mixtures. It makes no priority claim.

[Luner and Grimmer, arXiv:2402.12493v4, 28 May 2025](https://arxiv.org/pdf/2402.12493v4#page=12), Lemma 3.1 and Theorem 3.1, pp. 8 and 11, give the Huber benchmark and strict loss for every other average when the endpoint attains that benchmark. The relevant converse is the prose in §3.2.1 on p. 12. The display in Conjecture 3.3 instead asks for a gap strictly below the benchmark, which the Huber example precludes. The scalar proof improves on $U_1$ when $U_1>B$. It does not compare the average to a smaller target.

## Opening arguments

Normalize the minimizer, its value and gradient to zero. Write $g_i=f'(x_i)$, $y_i=x_i-g_i$ and $u_i=f_i-g_i^2/2$. For a positive endpoint gap, reflect each scalar run so that $p=g_N>0$. Reflection preserves all $a_i=g_N(x_i-x_N)$. A zero gradient would make the rest of the run stationary at a minimizer. Thus all visited gradients are nonzero, and each has the sign of its position. Smoothness at zero and the unit gradient step at $x_N$ give $p^2\le2f_N\le x_N^2$. If all $a_i\ge0$, monotonicity gives $g_i\ge p$ for every $i$. The upper interpolation inequality at the minimizer gives

$$
f_N\le p x_N-p^2/2\le p-(1/2+\textstyle\sum_i h_i)p^2\le B.
$$

This part needs no cap. It concerns one trajectory. When slopes of different signs occur on different extremizers, the trajectory-specific improving directions need not agree.

**Scaling correction.** For weights $t_j>0$ of sum one, use

$$
F(z)=\sum_j t_j f_j(z_j/\sqrt{t_j}),\qquad z_{i,j}=\sqrt{t_j} x_i^{(j)}.
$$

Positions and gradients scale by $\sqrt{t_j}$, function values by $t_j$. The phrase about scaling function copies by the square roots could give an incorrect function if read literally. This choice preserves unit smoothness, the recurrence and all weighted Gram entries. The general dilation $f(x)\mapsto r^2 f(x/r)$ multiplies distances by $r$ and gaps by $r^2$. It proves that a positive global maximum requires starting distance one. Conversely, for a separable objective in orthonormal coordinates, a nonzero starting displacement of magnitude $s_j$ contributes at most $s_j^2 U_1$ by the same dilation. A zero starting displacement stays fixed. Since $\sum_j s_j^2\le1$ and $U_1\le U$, equality with $U>0$ forces $U=U_1$ and equality in each nonzero component.

## Proof audit

### 1. Sharp reverse recurrence

The cap gives $|1-hg(x)/x|\le1$ at each visited point. On each side both $|g|$ and $|x-g|$ are nondecreasing with distance. At a stay the preceding state obeys $R'=G+R+(h-1)G'$, $G'\ge G$, $R'\ge R$ and $O'=O$. The cost has slope $a+(h-1)b$ in $G'$. This is positive for $h\ge1$ and selects an extreme of $[G,G/(1-h)]$ for $h<1$, allowing the whole interval at zero slope. At a crossing $q=h-1>0$, $G'=(G+R+R')/q$, $R'\ge O$ and $O'=R$. The slope in $R'$ is $a/q+b>0$. These calculations give exactly the three stated coefficient updates.

Minimizing the cost of each prefix gives a lower bound without assuming that every possible local choice extends to a whole run. The bound is sharp because one can reconstruct the minimizing choices in reverse. A crossing gives $G'=W/q\ge G+R$, so the new gradient dominates every later gradient magnitude. The residual is the nearest later residual on the new side or zero. On a stay, gradient and residual both dominate the next values on the same side. Induction therefore orders both quantities consistently on each side. Equal positions force equal prescribed gradients because their two ordered magnitudes sum to the same distance. Piecewise linear interpolation gives a nondecreasing derivative of Lipschitz constant at most one. The segment $[0,x_N]$ can be filled with $\min(t,p)$ since no visited positive point lies closer to zero. Integration attains $2f_N=p^2+2pY$.

Consequently any scalar maximizer has both $Ap+CY=1$ and $2f_N=p^2+2pY$. Otherwise this construction at the same $p,Y$, then dilation if needed, improves its gap. Moreover the cost inequalities telescope, so a strict loss at any reverse step precludes equality. At a tie an extreme choice can be fixed to compare the score of the entire sign pattern, even when the original optimizer uses an interior choice. Only the single-crossing case later needs strictness of individual stay choices.

### 2. Scores for a prescribed pattern

Expanding the square gives the claimed identity. For $A\ge C$ its upper bound is attained at $p=1/(2A-C)$ and $Y=(A-C)p/C$. For $A\le C$, $p^2+2pY=(p+Y)^2-Y^2\le1/A^2$, with equality at $Y=0$, $p=1/A$. The formulas agree at $A=C$. For a single crossing the stay costs satisfy $a\ge b$ before and after the crossing, so $a-(1-h)b>0$ for every short stay. This proves strict plateau choices throughout. The terminal coefficients are $A=(1+S)(1+V)/q$ and $C=(1+S)/q$, giving the stated score. The final positive run has constant gradient $p$.

### 3. A long stay after multiple crossings

Fix minimizing extreme choices. After reversing the final run of stays, the lower bounds $a'\ge1$, $b'\ge1$ and $a'+b'\ge1+\sigma$ follow as stated. In particular a long stay adds at least one to $b'$. Just after reversing the last crossing, the coefficient of $Y$ in $W$ is $1+1/q\ge2$ and the excess of its $p$ coefficient over its $Y$ coefficient is

$$
(a'+b'-1)/q+b'-1\ge\sigma.
$$

This gives $F(W)\ge4+4\sigma>1+2(\sigma+h)$ since $\sigma\ge1$ and $h\le2$. The $Y$ coefficients of $G$ and $R+O$ each stay at least one. All three component coefficient differences stay nonnegative. The stated increments of $W$ follow by subtraction, including $(1/q-1)G+(R+O)/q$ at a crossing. If $C$ increases by $t$ and $A-C$ does not decrease, $F$ increases by at least $2Ct+t^2$. This verifies the lower bounds $4h$ and $5$ on the two increases. They exceed twice the corresponding step lengths.

Just before reversing the earliest crossing we thus have $F(W)>1+2V$. That crossing gives preceding gradient $W/q$, and earlier stays cost at least $S W/q$ in addition to the distance of at least $W/q$ at its departure. The comparison in §2 now strictly favors the pattern retaining only the earliest crossing, with all original step lengths unchanged. Hence a maximizing multiple-crossing run crosses at $m$.

### 4. Even positive crossing count

The scaled recurrence starts at $(1,1,1+d)$. For a short stay, choosing the smaller of $x+hy$ and $x/(1-h)$ gives $x'-x=h\min(y,x')$, also valid at a tie. Long stays use $x'=x+hy>y$. Each crossing increases $x$ weakly, and each stay increases it by at least $h$. Alternating the $y,z$ updates through odd $r$ gives final $y=1+d+\sum_{j=1}^r x'_j$ with the sum over the subsequent crossings. This proves both coefficient bounds.

For $x>y$ the two comparison thresholds are valid because the later crossings use at most $2r$ total length, and $1+S=q/d\le1/d$. For $r\ge3$ the gap in $J\ge2x-1+(y-1)^2$ is $2(y-1)(x-y)\ge0$. For $d\ge3/4$, $(r+3/4)^2-4r$ is positive and increasing for $r\ge3$. For $d\le3/4$ the difference $1+r^2-(9/16)(4r+3)-3/2$ is $1/16$ at $r=3$ and then increases. The coefficient of $V$ in the same comparison is also positive.

For $r=1$, $w<y=w+1+d<x$. The right-endpoint sums for the nonincreasing function $1/\min(y,s)$ on $[w,x]$ are bounded above by its integral, as required. The estimate $\log 3<5/4$ follows from $1+5/4+25/32>3$. For $d\ge3/4$, the lower bound $(w+7/4)^2-3-2w-5/2$ is $1/16$ at $w=1$ and increases. For $d\le3/4$, after using $V\le x-1$ the coefficient of $x-y$ is $2(y-d^2)>0$. The remaining expression is increasing in $y\ge2+d$. Substituting $2+d$ gives the claimed concave cubic with endpoint values $4$ and $5/32$. Thus $x>y$ loses strictly to an attainable alternative. The branch $x\le y$ forces $Y=0$, including equality.

### 5. A fixed improving average and mixtures

With no crossings, oriented points decrease to $x_N$, so the opening bound applies. For $U_1>B$ some step exceeds one. Let $m$ be the last index with $h_m\ge1$ and $T=\sum_{i>m}h_i$. Put $P=\sqrt{2U_1}$ and $K=(2+T)P$. For a positive start, §§3–4 force a crossing at $m$ and $p=x_N=P$. Since the positive tail has gradients at least $P$, $x_m\le-(1+T)P$, and $K a_0+a_m\le-(2+T)P^3$. For a negative start crossing at $m$, both terms are negative. For a negative start staying at $m$, there is exactly one crossing, earlier than $m$. Then $a_m=(h_m+T)p^2$ and the claimed strict bound follows from $h_m\le2$, $x_N>0$ and $p\le P$. If $m=0$ both coefficients simply act on the same earlier point.

Derivatives restricted to $[-1,1]$ are uniformly bounded, equicontinuous and closed under uniform limits. Constant extension at both ends preserves admissibility. Iterates and integrated function values depend continuously on these derivatives and the start. Compactness thus gives a uniform negative bound on $g_N(z-x_N)$ near the maximizing set, where $z=(Kx_0+x_m)/(1+K)$. The smoothness remainder is at most $2\epsilon^2$. Away from that neighborhood the positive gap margin absorbs at most $2\epsilon+2\epsilon^2$. This proves a fixed choice of weights for the entire scalar class.

For $U=U_1>B$, the linear functional $K a_0+a_m$ on Gram data remains strictly negative on every convex mixture. Even if only the Gram entries are specified, interpolation gives

$$
f_N\le\langle g_N,x_N\rangle-\Vert g_N\Vert^2/2=U_1
$$

on a mixture of scalar maximizers, by the endpoint saturation in §1 and linearity. Thus if $U>U_1$ no such Gram mixture can reach $U$, including the case $U_1=B$. This covers all cases when the unrestricted worst gap exceeds $B$. It leaves open whether a nonseparable optimizer outside that hull can obstruct every average.

## Independent hand tests

* **Tied opposing directions.** Take $h=(2,3/2)$ and orient $x_2>0$. If $x_1<0$, then $x_2\le |x_1|/2\le1/2$. If $x_1>0$, then $x_2\le1-3p/2$, whence $2f_2\le2p-4p^2\le1/4$. Hence $2U_1=1/4>2B=1/8$, attained by $g(t)=\min(t,1/4)$ on $(-1,1,5/8)$ and by $g(t)=t$ on $(1,-1,1/2)$. Their $(a_0,a_1)$ are $(-13,3)/32$ and $(8,-24)/32$. Neither earlier index suffices on its own. Here $K=1$ makes both sums strictly negative.
* **A unit last step.** For $h=(2,1)$ a positive endpoint requires $x_1>0$, so $2f_2\le2p-3p^2\le1/3$. The derivative $\min(t,1/3)$ gives equality on $(-1,1,2/3)$. The last index with length at least one is $m=1$, a stay. The slopes $(-5,1)/9$ satisfy the claim with $K=2/\sqrt3$.
* **An interior tie in a fixed pattern.** For $h=(2,2,2/3)$ with two crossings, the cost coefficients before the short stay are $(1,3,2)$, so the stay slope vanishes. The positions $(1,-7/9,7/9,1/3)$ and gradients $(8/9,-7/9,2/3,1/3)$ satisfy every update and both monotonicity tests. The preceding gradient $2/3$ lies strictly inside $[1/3,1]$. This illustrates why minimizing extreme choices suffice for evaluating a pattern but do not describe every possible realization of that cost.

## Readability recommendations

1. Lead with the tied two-step test. It explains both the need for one common direction and the role of the two selected iterates. Keep the gradient-norm example separate as context.
2. Define $U$ and $U_1$ together. Reserve $P$ for $\sqrt{2U_1}$ in the scalar theorem and use $K$ for the coefficient of $x_0$ to avoid reusing the starting radius $D$. Use “set of scalar maximizers” until taking a convex hull, since scalar Gram data obey a rank constraint.
3. Introduce the reverse state as a way to find the least required starting radius for fixed endpoint data. Explain that $O$ stores the residual constraint needed on changing sides. Separate the prefix lower bound from its simultaneous realization. State explicitly why a tie can be resolved by either extreme for score comparisons.
4. Give the optimizing $p,Y$ in §2 and one sentence motivating the coefficient comparison. A larger required radius for fixed endpoint data reduces the attainable score after normalization. In §4 explain that the split at $3/4$ makes one of the two competitors uniformly stronger, with the small margins computed above.
5. State the two alternatives $U>U_1$ and $U=U_1>B$ explicitly. The resulting obstruction exclusion does not require assuming that all unrestricted optimizers come from scalar trajectories.

**Integration note.** The revised proof starts with the first hand test, adopts the scaling correction and notation above, and explains the radius minimization, ties, coefficient comparison and two alternatives for mixtures. This report retains the assessment of the scalar result. The separate discussion of gradient-norm examples has been omitted from both texts.
