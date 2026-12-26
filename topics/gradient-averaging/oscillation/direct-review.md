# Independent check of the direct averaging theorem

Agent-assisted mathematical review for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693), 25 December 2026. I had no role in developing the submitted proof. This was a nonblind review. The projection construction and the residual test below are independent checks. No Lean or Rocq verification or priority assessment.

**Verdict.** The partial theorem passes. I found no gap in either branch. For steps in $[1,2]$, total $S\ge128$ and unrestricted endpoint supremum $U\ge1/(2m_1^2)$, the specified fixed average has worst objective gap strictly below $U$. Equality in the hypothesis is included. The large-product branch already works for $S\ge8$. The first average has the stated non-strict upper bound for every positive length in this step range.

## What this checks

I compared the submitted draft with the topic README, the problem statement in issue 693 and the local copy of [Anonymous, version 0.1.0-candidate, §2, p. 4 and §15, Conjecture 1, p. 19](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19). The source divides the objective gap by $LR^2/2$. The draft divides it by $LR^2$, so the Huber benchmark here is $B=1/(2+4S)$. The function is convex on a finite-dimensional Euclidean space with $1$-Lipschitz gradient, $f(0)=\min f=0$ and $\Vert x_0\Vert\le1$. The weights can depend on the schedule alone. The supremum ranges over all these instances and dimensions. Both averages meet this requirement.

The source asks about all positive schedules. Even within the long schedules studied here, the direct theorem leaves $B<U<1/(2m_1^2)$ open in general. Indeed $m_1<S/10$ implies $m_1^2<1+2S$ for $S\ge128$. The theorem neither treats the gradient norm nor guarantees strict improvement in every prescribed dimension. No exchange of infimum and supremum or existence of a worst-case optimizer is needed.

## Upper bounds

I checked the sign and order of the interpolation inequalities against [Taylor, Hendrickx and Glineur, arXiv v6, Theorem 4 and Corollary 1, p. 10](https://arxiv.org/pdf/1502.05666v6#page=10). Substituting $\mu=0$, $L=1$ and completing the squares gives exactly $I_{ij}=u_i-u_j-g_j\cdot(y_i-y_j)$. In particular $I_{\star i}=g_i\cdot y_i-u_i$ and $I_{i\star}=u_i$.

**Averaging.** The root equation gives $q+A/M^2=1$. The smooth upper bound based at $x_i$ applied with displacement $b-g_i$ cancels both mixed terms and gives $f(y_i+b)\le u_i+\Vert b\Vert^2/2$. Translating *all* the sites, including the zero minimizer, by $b=q x_N$ adds exactly $q x_N$ to their weighted mean. Thus the output uses no minimizer information. Since $h_i\ge1$, every $y_i$ is a convex combination of $x_i,x_{i+1}$. Since $q^2=c/M^2$, inequality (1) gives the stated guarantee. Expanding a step gives (3) with surplus $2h_i I_{\star i}$. Dropping the nonnegative $\rho_i G_i$ establishes the first average.

**Tail bound.** I obtained the following identity for the difference between $G_i$ and the right side of (5). Write $d_j=2h_j I_{\star j}+\rho_jG_j$. That difference equals

$$
\frac{\Vert x_i+x_N-2y_i\Vert^2}{4}
+\frac12\sum_{j=i}^{N-1}(2h_j I_{ij}+\rho_j G_j)
+\frac{\Vert (1-\lambda)x_i-x_N\Vert^2}{4(1-\lambda)}
+\frac{\lambda}{4}\sum_{j=i}^{N-1}d_j .
$$

All terms are nonnegative. Also $h_j(G_j-G_{j+1})=2(I_{j,j+1}+I_{j+1,j})+(2-h_j)\Vert g_j-g_{j+1}\Vert^2$. Thus each $G_j$ with $j<r$ dominates each $G_i$ on the averaging tail, including when some steps are two. The product comparison follows from

$$
1-p_r^2=\sum_{j<r}p_j^2\rho_j\le\sum_{j<r}\rho_j.
$$

For $p_r<97/100$ this pays for $\sum_i\omega_iG_i/20$. Using (5) with $\lambda=1/4$ subtracts $1/(48\cdot20)$ from the endpoint coefficient. Interchanging the two finite sums in $\sum_i\omega_i H_i$ yields precisely (6).

**Strictness.** Minimality of $r$ gives $\tau_r>S/16-2\ge3S/64$, even at $S=128$. On the support of $\omega$, one has $3\tau_r/4<\tau_i\le\tau_r$ and $s_l-s_r\ge\tau_r/4$. Hence $w_j\ge9h_j/10$ and $A-S=\sum_i\omega_i\tau_i/320>9S/81920$. At $S/10$, the quadratic defining $m_1$ has value $S(S/100-1/10-1-1/20000)>0$. Further $959/960>(1799/1800)^2$ and $9/81920>1/18000+1/20000$. These strict inequalities imply $M>m_1$ as claimed. This uniform margin survives taking the supremum.

## Attempt to falsify the endpoint construction

A scalar coordinate can violate interpolation. I checked the proposed vector witness directly by asking if every gradient is a nearest point of the same convex polytope. In the assembled data $u_i=g_i\cdot y_i$. Therefore $I_{ik}=(g_i-g_k)\cdot y_i$. Let $C$ be the convex hull of zero and the listed gradients. All these inequalities hold exactly when $g_i$ is the projection of $x_i$ on $C$ for every visit. In that case an explicit convex interpolant is

$$
f(x)=\max_{z\in C}\left(x\cdot z-\frac12\Vert z\Vert^2\right).
$$

Completing the square gives the projection as the unique maximizer. Bounding a function increment by the linear increments at the old and new projections, then using nonexpansiveness of projection, gives differentiability and a $1$-Lipschitz gradient. The presence of zero in $C$ makes $f(0)=0$ a minimum. At each visit the value is $u_i+G_i/2$. Scaling all sites and gradients by $1/\Vert x_0\Vert$ scales all values by $1/\Vert x_0\Vert^2$. This gives a second realization argument in the claimed dimension $r$.

**All ordered pairs.** In coordinate $j$, solving the steps backwards from $x_j=1$ gives the stated alternating prefix. The later $y_l$ equals $(S-s_l+P)b_j$. At an earlier source the coordinate vanishes in the projection test, and after both indices cross the cut their gradients agree. A comparison with zero is nonnegative. The only remaining source-target pairs are $l>i$ across $i<j\le l$, with exactly the terms in (4). In each adjacent pair, the possible loss is $p_i(\sqrt{b_{j+1}}-\sqrt{b_j})$. Dividing by $b_j^{3/2}+b_{j+1}^{3/2}$ bounds it by $p_i h_j/4\le1/2$, using $(1+q')(1+(q')^3)\ge4(q')^2$. The positive terms after the same division average $p_j,p_{j+1}$ with positive weights, so are at least $97/100$. An odd final cut adds a positive term. This covers $r=N$ and all $l>r$ as well. The aggregate test survives the negative scalar contributions.

**Size of the gap.** The initial squared norm is $\sum_j\sqrt{Z_j}/p_j$ and the endpoint value before normalization is $(P+1/2)\sum_j p_j Z_j^{-3/2}$. Each of the first $r$ factors $h_i-1$ is at least $p_r=p$. Consequently the integral of $Z^{-3/2}$ is at most twice its right-endpoint sum and that of $Z^{1/2}$ is at least $1+p$ times its right-endpoint sum. Their ratio is increasing in the upper endpoint. At $15S/16$, writing $a=5S/4$, it is $3a^{-2}/(1-1/8)=384/(175S^2)$. For $S\ge8$, $S-2\sqrt S-2>0$ and $m_0^2\ge S+\sqrt S$. The lower bound for $2m_0^2 U$ is therefore at least $5560719/5468750>1$. Even at $p=97/100$ the first average strictly improves the unrestricted worst endpoint.

## Reproduction and exposition

Use Python 3.10 or later with assertions enabled. I ran Python 3.13.5 using only the standard library. Run the first command beside the submitted draft and the second beside this review.

~~~sh
python3 -B check_direct.py
python3 -B check_projection.py
~~~

Observed output follows.

~~~text
PASS. 2006 ordered interpolation comparisons and 20 distance identities.
Schedules, support tests, negative scalar terms 76 36048 87451
Full residual identities 18
~~~

The submitted comparison count excludes diagonal identities. The independent [projection test](check_projection.py) reconstructs each coordinate from the cut, infers gradients from successive visits, encloses square roots by rational intervals and checks all projection inequalities and the normalized endpoint comparison. It tests schedules with exact product threshold, exact cut threshold, single perturbations in every position for five lengths, and tails containing unit steps. All 87,451 negative coordinate contributions were compensated in the full comparisons. The second test expands the entire difference in (1) into interpolation slacks and squared norms for six small-product schedules on three arbitrary scalar data sets each. The tests check algebra, with the all-length guarantees established by the inequalities above.

For clarity I suggest stating convexity, the gradient Lipschitz bound and the starting norm bound explicitly in the theorem setup. Giving $1-p_r^2=\sum_{j<r}p_j^2\rho_j$ would explain where the spare coefficient comes from. The projection identity $I_{ik}=(g_i-g_k)\cdot y_i$ can help readers see why the coordinate contributions must be combined before testing the inequalities. These are exposition suggestions only.

Reviewed drafts before integration edits, with SHA-256 digests.

~~~text
5397b19f66467f644fde5fe5aa7d54c55cd8cd59603d7ce079cb30a7661869b7  direct.md
61949703e7ae0c912f8a596ad9437d37a904ead172db61e707be234970c99d15  check_direct.py
~~~
