# A sharp endpoint and averaging classification at an arbitrary junction

Partial theorem for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693). ProgramComputer with OpenAI Codex, 25 December 2026. [Independent agent-assisted review](junction-audit.md). No Lean or Rocq verification or priority claim.

The [final-step theorem](prefix-affine.md) compares a short last step with a long one. Here the step can occur anywhere. Two scalar trajectories compete. One stays on a constant positive gradient. The other crosses the minimizer at the distinguished step and then has a constant negative gradient. We first match their larger objective value under two assumptions. We then characterize when the crossing trajectory is sharp without assuming either one.

## The class and the conclusion

Use [the normalized model](summary.md) throughout. Split a positive schedule into a prefix of $n$ steps of total length $r$, one distinguished step $a>0$, and a suffix of total length $T$. Both surrounding schedules may be empty. Put $D=1+r$, $P=1+2T$ and $b=a-1$. We need two assumptions in unrestricted dimension.

1. The prefix, ending at $x=x_n$ with gradient $g=g_n$, satisfies the potential bound (P) in [the prefix note](prefix-affine.md) for all starts and all smooth convex instances. Thus $\Vert x_0\Vert^2\ge\Vert x\Vert^2+2r f(x)+rD\Vert g\Vert^2$.
2. The endpoint worst gap of the suffix alone equals $1/(2P)$.

No product condition on either surrounding schedule is assumed. The potential hypothesis and its source attribution are discussed in [the prefix note](prefix-affine.md), including the junction step of Zhang and Jiang, and Grimmer, Shu and Wang. Their composition results already provide the sharp Huber value at the junction for the corresponding classes. We make no claim of a wider class than Zhang and Jiang at the critical step. See the [comparison in the review](junction-audit.md#claim-and-literature-comparison). The argument here handles both sides of that junction. The lower witnesses below are the Huber and asymmetric Huber constructions, as credited in [the prefix review](prefix-review.md).

**Theorem 1.** On the entire class above the exact endpoint worst gap is

$$
U=\max\left(\frac1{2(P+2(r+a))},\frac{b^2}{2P D^2}\right).
$$

Whenever the second expression is strictly larger, a fixed convex average of $x$, $x-ag$, and the endpoint strictly improves $U$. Otherwise the endpoint attains the Huber benchmark and every other average strictly loses. Thus the sharp threshold in $a$ is $1+b_{\star}$, where $b_{\star}>0$ solves $2b_{\star}^2+P b_{\star}=P D$.

## A suffix bound with a translated reference point

We will shift the reference point in the suffix estimate. This would usually spoil interpolation at the minimizer. Equality on the constant-gradient trajectory lets us restore the missing inequalities in one extra dimension. Compare the translation in [Grimmer, Shu and Wang, Proposition 4 and (17), p. 21](https://arxiv.org/pdf/2410.16249v2#page=21).

At a site $i$ put $y_i=x_i-g_i$, $u_i=f_i-\Vert g_i\Vert^2/2$. Include the zero minimizer $\star$ with all data zero. The necessary and sufficient [interpolation inequalities](summary.md#lemma-1-fixed-averages-and-one-adversarial-trajectory) in these variables are

$$
I_{ij}=u_i-u_j-g_j\cdot(y_i-y_j)\ge0,\qquad I_{i\star}=u_i,\quad I_{\star i}=g_i\cdot y_i-u_i.
$$

Here the last two identities specialize the first formula. Dilation by $d>0$ multiplies all points and gradients by $d$, all values and slacks by $d^2$. This follows from $f_d(t)=d^2 f(t/d)$ and extends the unit-radius bounds to homogeneous bounds for arbitrary starts. A zero start is stationary.

Write $z=x-ag$ for the start of the suffix and $F$ for its final gap. Put $y=x-g$ and $u=f(x)-\Vert g\Vert^2/2$. For every $0\le\alpha\le1$ we claim

$$
2P(F-\alpha u)\le\Vert z-\alpha y\Vert^2.\tag{1}
$$

Translate every suffix site by $-\alpha y$, subtract $\alpha u$ from its function value and keep its gradient unchanged. Keep the origin fixed. The finite comparisons and updates persist. Each comparison $I_{\star j}$ becomes

$$
(1-\alpha)I_{\star j}+\alpha I_{nj}\ge0.
$$

Only the reverse comparisons $I_{j\star}$ can fail. If $T=0$ the one comparison above gives $F-\alpha u\le k\cdot(z-\alpha y)-\Vert k\Vert^2/2$ with $k=\nabla f(z)$. Completing the square proves (1).

Suppose $T>0$. Start a scalar Huber trajectory at one with derivative $t\mapsto\min(t,1/P)$ and value zero at zero. Its gradients are all $1/P$. Its smallest $u_j$ equals $T/P^2>0$ and its endpoint gap is $1/(2P)$. Form the orthogonal direct sum of the translated data with a dilated copy of this trajectory by concatenating points and gradients and adding values. Every comparison slack adds. A single sufficiently large dilation therefore makes all finitely many comparisons nonnegative, including each $I_{j\star}$.

Interpolation now gives a genuine instance. Apply the homogeneous suffix estimate and subtract the scalar copy's exact equality. The result is (1). This use of an extra coordinate requires the unrestricted suffix hypothesis. The proof also works for any convex combination of lifted pairs $(y_i,u_i)$ from the same function in place of $(\alpha y,\alpha u)$. The shifted $I_{\star j}$ then becomes the corresponding convex combination of $I_{ij}$. This form gives a [recursive averaging bound](recursion.md).

## The benchmark side

Write $v=g\cdot y-u\ge0$. The potential hypothesis gives

$$
\Vert x_0\Vert^2\ge\Vert y\Vert^2+2D u+2v+D^2\Vert g\Vert^2.\tag{2}
$$

Set $Q=P+2(r+a)=P+2D+2b$, $H=Q-D=P+D+2b$ and $s=P/Q$. The benchmark is at least the crossing expression exactly when $sD^2\ge b^2$. Use

$$
\alpha=\frac{D+b}{H},\qquad 1-\alpha=\frac{P+b}{H}.
$$

These numbers lie in $(0,1)$ since $P\ge1$, $D\ge1$ and $b>-1$. The choice makes the translated suffix start $z-\alpha y$ equal to $P g$ on the constant-gradient Huber trajectory with $y=H g$.

Subtract (1) from $s$ times (2), using $z-\alpha y=(1-\alpha)y-bg$. Collecting terms gives

$$
s\Vert x_0\Vert^2-2P F\ge
\frac{sD^2-b^2}{H^2}\Vert y-Hg\Vert^2+2\left(s+\frac{b(P+b)}H+\frac{sD^2-b^2}H\right)v.\tag{3}
$$

Indeed the coefficient on $\Vert y\Vert^2$ is $s-(P+b)^2/H^2=(sD^2-b^2)/H^2$. Half the coefficient on $u$ before replacing $u=g\cdot y-v$ is $sD+b(1-\alpha)-P\alpha=-(sD^2-b^2)/H$. The coefficient in parentheses on the right of (3) is

$$
\frac{P}{QH}(aQ+D(D-1))>0.
$$

Thus $F\le\Vert x_0\Vert^2/(2Q)$. This includes $0<a\le1$. In that range $b^2 Q\le D^2P$ because $(1-a)^2(1+2r+2a)\le1+2r\le D^2$ and $P\ge1$. For $a>1$ the identity

$$
b^2Q-D^2P=(D+b)(2b^2+Pb-PD)
$$

gives the claimed threshold.

## The crossing side and a strict average

Suppose $b^2Q>D^2P$. In particular $b>0$. Put $R=b/D$, $\alpha=\max(0,1-R)$ and $c=DR^2+b(1-\alpha)-P\alpha$. For $0<R\le1$ we have $c=2b^2/D-P(1-R)>0$ by the threshold inequality. For $R\ge1$ we have $c=DR^2+b>0$.

Using (1) and (2) again, the coefficient of $\Vert g\Vert^2$ cancels. The remaining terms give

$$
R^2\Vert x_0\Vert^2-2P F\ge (R^2-(1-\alpha)^2)\Vert y\Vert^2+2c u+2(R^2+b(1-\alpha))v\ge 2c f(y).
$$

The last inequality uses $u\ge f(y)$ by smoothness. [Anonymous, Proposition 2, p. 7](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=7) already extracts an improving average from positive slack proportional to a squared norm. Here the slack directly controls $f(y)$. The point $y=(1-1/a)x+(1/a)(x-ag)$ lies on the distinguished segment. Consequently the fixed average

$$
\frac{P x_N+c y}{P+c}
$$

has, by convexity, worst gap at most $R^2/(2(P+c))$, strictly below the crossing value $R^2/(2P)$. The calculation is uniform over instances and dimensions.

## Attainment

The Huber derivative $t\mapsto\min(t,1/Q)$ started at one realizes the first expression with constant gradient. It is strictly positive on the entire visited interval, so every other convex average gives a strictly larger gap on this same instance.

When $a>1$, use the derivative equal to the projection of the scalar argument onto $[-b/(DP),1/D]$ and start at one. The prefix has constant gradient $1/D$ and ends at $1/D$. The distinguished step lands at $-b/D$, and the suffix has constant gradient $-b/(DP)$ through its endpoint. Integration from zero gives final gap $b^2/(2P D^2)$. These lower bounds prove the formula. Under the stated unrestricted hypotheses the resulting estimates and the strict improvement also hold in every fixed dimension, since the upper bounds are uniform and the examples scalar.

## Converse at the junction and a test for every sharp crossing

The same construction also gives a converse. Its significance is that sharpness of the crossing example at a single schedule can force two separate guarantees, one on each side of the distinguished step.

**Theorem 2.** Drop both structural assumptions and assume only $a>1$. Use $R=b/D$ and retain the same $P=1+2T$. The unrestricted endpoint worst gap equals $R^2/(2P)$ if and only if both of the following statements hold.

* The suffix has endpoint worst gap $1/(2P)$.
* One common $\alpha\in[0,1]$ works on every normalized prefix history, with

$$
\Vert(1-\alpha)y-bg\Vert^2+2P\alpha u\le R^2\Vert x_0\Vert^2.\tag{4}
$$

Sufficiency follows from (1) and the crossing witness. We prove necessity by adding potential violations in independent coordinates to a large copy of that witness. All contacts between the two sides that need repair acquire strict slack from the large copy.

### Necessity for the suffix

If $T=0$ the suffix is automatically sharp. For $T>0$, take arbitrary suffix data starting at $z$ and put $g=-z/b$. Attach a prefix with constant gradient $g$, started at $Dg$, ending at $x=g$. For its sites $i$ through $x$ write $s_i$ for the sum of steps still to go *before* the distinguished step. Then $y_i=s_i g$, $u_i=s_i\Vert g\Vert^2$, and $x-ag=z$. These prefix data satisfy interpolation internally and with the minimizer.

For a suffix site $j$ the two cross comparisons require

$$
u_j-g\cdot y_j\ge0,\qquad v_j+s_i(\Vert g\Vert^2-g\cdot g_j)\ge0.
$$

Here $v_j=I_{\star j}\ge0$. The second comparison already holds when $s_i=0$. Add, by orthogonal direct sum, a large scalar Huber suffix started at $-b/D$ with constant gradient $-b/(DP)$, and the corresponding constant-gradient prefix. In this added block the first comparison is strict at every suffix site since $u_j>0$ and $g\cdot y_j<0$. The second is strict whenever $s_i>0$. The direct sum adds all slacks and therefore makes the combined data interpolable. The added block is an exact crossing extremizer, so subtracting its equality from the hypothesized upper bound gives

$$
2P F\le R^2\Vert Dg\Vert^2=\Vert z\Vert^2
$$

for the original suffix. The usual Huber example supplies equality in the supremum.

### Necessity for the prefix

Fix any prefix history, including the query at $x$, and form the prescribed suffix start $z=y-bg$. Choose $\alpha$ minimizing

$$
A(\alpha)=\Vert z-\alpha y\Vert^2+2P\alpha u
$$

on $[0,1]$. Set $k=(z-\alpha y)/P$. Assign gradient $k$ throughout the suffix, with lifted data at each elapsed step sum $s$ of the suffix, including $0$ and $T$, given by

$$
y_s=\alpha y+(2T-s)k,\qquad u_s=\alpha u+(2T-s)\Vert k\Vert^2.
$$

These prescribe the correct points $x_s=y_s+k=z-sk$. All suffix internal comparisons hold with equality. Its endpoint gap is $A(\alpha)/(2P)$. The minimization condition gives

$$
(t-\alpha)(u-k\cdot y)\ge0\qquad(0\le t\le1).
$$

For $t=0,1$ these are exactly the comparisons from the minimizer and from the junction query $x$ to each suffix site. The comparisons from a suffix site to the minimizer hold since $u_s\ge0$.

The remaining comparisons can be repaired by the same orthogonal addition. For clarity, the comparison from an earlier prefix site $j$ to any suffix site is

$$
u_j-k\cdot y_j-\alpha(u-k\cdot y)\ge0.
$$

In the scalar crossing witness $y=u=0$, $k<0$, $u_j,y_j>0$ strictly before the junction. Thus the comparison is strict there. In the reverse direction the comparison is

$$
(1-\alpha)I_{\star j}+\alpha I_{nj}+(2T-s)(\Vert k\Vert^2-g_j\cdot k)\ge0.
$$

This already holds for $T=0$, and when $T>0$ the scalar crossing block makes it strict even for $j$ at the junction. This repairs all cross comparisons. The added block works with the same $\alpha$ since its $y=u=0$. Subtracting its equality from the full bound gives $\min_{\alpha}A(\alpha)\le R^2\Vert x_0\Vert^2$ for the original prefix.

For prefixes with $\Vert x_0\Vert\le1$ the difference $A(\alpha)-R^2\Vert x_0\Vert^2$ is affine in the compact convex set of prefix Gram data and values, and convex and continuous in $\alpha$. [Sion's minimax corollary, p. 174](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-p.pdf#page=5) therefore exchanges maximum over histories with minimum over $\alpha$. This gives one common $\alpha$ satisfying (4). Dilating proves the same for arbitrary starts. This completes the characterization.

### At the critical value the original two hypotheses are necessary

At $2b^2+Pb=PD$ we have $R^2=P/Q$ and $P(1-R)=2DR^2$. Take the Huber history with constant scalar gradient $1/Q$ and start one. On this history the left side of (4) is a strictly convex quadratic in $\alpha$, minimized at the unique point with $(1-\alpha)H-b=P$. At that point its value is $P/Q$ by the coefficient identity underlying (3), since (2) is exact on the Huber history. Hence (4) forces $\alpha=(D+b)/H=1-R$. Substitution and division by $R^2$ give exactly

$$
\Vert y-Dg\Vert^2+4D u\le\Vert x_0\Vert^2.
$$

This is (P') of [the prefix note](prefix-affine.md#4-an-exact-characterization-of-the-prefix-hypothesis). For completeness the implication to (P) works as follows. Initially suppose the queried prefix gradients, including $g$, are independent. Translate every finite prefix point by a vector $d$ satisfying $g_i\cdot d=-v_i$ simultaneously, preserving values and gradients. This kills all $v_i$ and preserves all other interpolation inequalities. On these data (P') equals (P). The change to $\Vert x_0\Vert^2-\Vert x\Vert^2$ is $-2\sum_{i<n}h_i v_i\le0$, so (P) holds for the original prefix too. For dependent gradients add an arbitrarily small orthogonal block with independent gradients from a diagonal quadratic with sufficiently many distinct eigenvalues in $(0,1)$. Independence follows from the successive degrees of $\prod_{j<i}(1-h_j t)$ after factoring out the nonzero eigenvalue and initial component. Apply the independent case to this sum, then take the added block to zero.

Thus at the distinguished threshold, sharpness of the whole schedule is **equivalent** to the prefix potential bound and suffix Huber sharpness together. This necessity uses the unrestricted dimension quantifier.

## Algebra regression

Run [`python3 -B check_junction.py`](check_junction.py) with the Python standard library. It checks both polynomial residual decompositions where used, the threshold and scalar endpoint values with exact rational arithmetic. The run on 25 December 2026 printed `37422 passed`. The grid varies $D=1,3/2,\ldots,4$, $P=1,3/2,\ldots,5$, $b=-3/4,-1/2,\ldots,9/2$ and each of $y,g,u$ independently over $\lbrace -1,0,2\rbrace$. The test aids transcription checking. It does not verify interpolation, minimax or the new necessity argument.

## A consequence for competing scalar crossings

For each index $i$ with $h_i>1$, define

$$
D_i=1+\sum_{j<i}h_j,\qquad P_i=1+2\sum_{j>i}h_j,
\qquad L_i=\frac{(h_i-1)^2}{2D_i^2 P_i}.
$$

If $U=L_i$, then **every other** $L_j$ is strictly below the full benchmark $B$. In particular, as soon as two different such scalar adversaries meet or exceed $B$, the unrestricted endpoint worst gap strictly exceeds all of the single-crossing lower bounds.

To see this let $l<m$ be two crossing positions and put $E=1+\sum_{l<j<m}h_j$. If $U=L_l$, the suffix starting immediately after $l$ is sharp by the characterization. Applying the scalar crossing at $m$ inside that suffix gives $L_m\le(E/D_m)^2/(2P_l)$. If instead $U=L_m$, apply (4) for the prefix ending just before step $m$. Within this prefix take the scalar crossing at $l$ with the negative plateau chosen so that the gradient at the junction $m$ equals the position there. Its magnitude is $(h_l-1)/(D_l E)$. At the junction $u=y=0$. Formula (4) forces that magnitude to be at most $1/D_m$, whence $L_l\le(E/D_m)^2/(2P_l)$.

In both cases the upper bound obtained for the other crossing is strictly below $B$. Indeed $D_m=E+W$ with $W=\sum_{j\le l}h_j>0$, and $P_l\ge E$. Thus $P_l(D_m/E)^2>P_l+2W=1+2\sum_j h_j$. This rules out a tie between distinct crossing witnesses at the unrestricted optimum. It makes no claim about mixtures of other extremizers.

## From one sharp crossing to the whole range

Write $t=(1-\alpha)/b$. Criterion (4) is then equivalent to

$$
\Vert g-ty\Vert^2+\frac{2P(1-bt)}{b^2}u\le D^{-2}\Vert x_0\Vert^2,\qquad 0\le t\le 1/b.\tag{5}
$$

This test compares different values of the distinguished step while holding the surrounding steps fixed. For example, if two distinct $\alpha_1,\alpha_2$ satisfy (4), use their midpoint. The quadratic identity saves $\tfrac14(\alpha_1-\alpha_2)^2\Vert y\Vert^2$ on the right side of (4). As $\Vert y\Vert^2\ge2f(y)$, this gives an improving convex mixture with $y$ by the argument following (3).

The [interval calculation](saturation.md#1-a-prefix-interval-that-works-for-every-suffix) gives the exact set of sharp crossings from one test on the prefix. It also explains why only the smallest sharp value can still matter for the averaging question. The [finite-pair example](finite-gap.md) shows why the weaker norm bound from that test cannot simply replace the primitive hypothesis.

## Source details

The benchmark and averaging obstruction at equality are in [Luner and Grimmer, arXiv 2402.12493v4, Lemma 3.1 and Theorem 3.1](https://arxiv.org/pdf/2402.12493v4#page=8). The target here is the unrestricted objective-gap implication in [Anonymous, v0.1.0-candidate, §15, Conjecture 1](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.pdf#page=19). The crossing lower bound is [Tsai, Fatkhullin, Zhang and He, arXiv 2607.02053v1, Lemma 3.1 (10), pp. 15–16](https://arxiv.org/pdf/2607.02053v1#page=15) with their factor-of-two normalization removed. For the prior junction guarantee see [Zhang and Jiang, arXiv 2410.12395v2, Theorems 2.6 and 3.2](https://arxiv.org/pdf/2410.12395v2#page=6) and [Grimmer, Shu and Wang, arXiv 2410.16249v2, Theorem 1](https://arxiv.org/pdf/2410.16249v2#page=6), under the respective assumptions of those works. In the latter theorem use their $\alpha=1/D$ and $\beta=1/P$ to recover the same critical step. Smooth interpolation is [Taylor, Hendrickx and Glineur, Theorem 4](https://arxiv.org/pdf/1502.05666v6#page=10). These are the relevant primary sources, without a claim of exhaustive prior-art search for the partial results here.
