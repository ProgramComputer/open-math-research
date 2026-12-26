# The finite-pair test is strictly weaker than the primitive inequality

Research note for [issue 693](https://github.com/ProgramComputer/open-math-research/issues/693). ProgramComputer with OpenAI Codex, 25 December 2026. This is an obstruction to a proposed proof route. The original averaging question remains open. [Independent agent-assisted review](finite-gap-review.md). No Lean or Rocq verification or priority claim.

## Why these two tests matter

A possible route to the gap converse is to analyze the schedules at which a scalar trajectory crossing the minimizer once attains the worst endpoint value. The [prefix interval argument](saturation.md#1-a-prefix-interval-that-works-for-every-suffix) shows that sharpness of that crossing requires a norm inequality for the steps preceding the crossing. If that inequality forced the [primitive condition](prefix-affine.md#4-an-exact-characterization-of-the-prefix-hypothesis), the junction bound would give a strictly improving average. The following example rules out that implication for unrestricted prefixes. The [threshold calculation](saturation.md#5-strict-improvement-including-the-smallest-sharp-crossing) treats this particular prefix by a different argument.

Let $x_{i+1}=x_i-h_i g_i$ for $0\le i<n$, with gradients $g_i$ of a convex function with 1-Lipschitz gradient. Put $y_i=x_i-g_i$, $u_i=f_i-\Vert g_i\Vert^2/2$. The [finite interpolation constraints](summary.md) are

$$
I_{ij}=u_i-u_j-\langle g_j,y_i-y_j\rangle\ge0,\qquad 0\le i,j\le n.
$$

Set $D=1+\sum_{i<n}h_i$, $X=x_0-y_n$ and $E=\Vert X\Vert^2-D^2\Vert g_n\Vert^2$. The weak test requires $E\ge0$ for every such finite data set. The primitive test requires

$$
E\ge 2\sum_{i<n} h_i I_{ni}.
$$

Indeed $I_{ni}=u_n+I_{\star i}-\langle g_i,y_n\rangle$ in coordinates centered at a zero-valued minimizer. Expand $X=x_0-y_n$ and substitute $\sum h_i g_i=x_0-x_n$ to recover (Z) of [the prefix note](prefix-affine.md). We show separation even with a minimizer of value zero at the origin.

## 1. Universal certificate for the weak test

Fix $h=(3/2,7/4,3/4)$, $n=3$, $D=5$. Then $4X=6g_0+7g_1+3g_2+4g_3$. Use the matrices $L$ and $M$ below. Each row lists entries in increasing column order, starting at zero.

| $i$ | Row of $L$ | Row of $M$ |
| --- | --- | --- |
| 0 | $(0,224,3,8)$ | $(32,12,-228)$ |
| 1 | $(25,0,267,448)$ | $(12,19,-171)$ |
| 2 | $(90,12,0,1344)$ | $(-228,-171,4755)$ |
| 3 | $(120,504,1176,0)$ | — |

The certificate is

$$
27\cdot16 E=8\sum_{i,j} L_{ij} I_{ij}+\sum_{i,j<3}M_{ij}\langle g_i-g_3,g_j-g_3\rangle.
$$

To verify it, first cancel the $u_i$ by equality of corresponding row and column sums of $L$. Write $4(y_i-y_3)$ as the combination $4X-4g_i-\sum_{j<i}4h_j g_j$. Subtracting the slack sum from the left now gives a quadratic form in four gradients with zero row sums and leading block $M$. Zero row sums let us subtract $g_3$ from all four arguments without changing the form. The leading principal minors of $M$ are $32,464,1218624$, all positive. Hence $E\ge0$ in every dimension, with equality only for constant gradients.

## 2. Planar violation of the stronger test

Take $4x_0=(155,245)$ and these data.

| $i$ | $g_i$ | $4y_i$ | $4u_i$ |
| --- | --- | --- | --- |
| 0 | $(34,14)$ | $(19,189)$ | 2311 |
| 1 | $(-17,14)$ | $(19,105)$ | 1135 |
| 2 | $(10,9)$ | $(30,27)$ | 543 |
| 3 | $(10,9)$ | $(0,0)$ | 0 |

The points $x_i=y_i+g_i$ satisfy the prescribed updates. Direct substitution gives these finite comparisons.

| $i$ | $4 I_{i0}$ | $4 I_{i1}$ | $4 I_{i2}$ | $4 I_{i3}$ |
| --- | --- | --- | --- | --- |
| 0 | 0 | 0 | 420 | 420 |
| 1 | 0 | 0 | 0 | 0 |
| 2 | 126 | 687 | 0 | 0 |
| 3 | 981 | 12 | 0 | 0 |

Adding the zero minimizer imposes $u_i\ge0$ and $I_{\star i}=I_{3i}\ge0$, since $y_3=u_3=0$. Thus smooth convex interpolation gives an actual function realizing these data. A common dilation can put the start in the unit ball. All terms in the two tests scale quadratically. But on the displayed data,

$$
16E=11650,\qquad 16\left(E-2\sum_{i<3}h_i I_{3i}\right)=-290.
$$

This violates (Z). On this individual history the slack in (P) is positive. The implication from **universal** (P) to (Z) uses the [translation argument](prefix-affine.md#4-an-exact-characterization-of-the-prefix-hypothesis) in unrestricted dimension.

The [integer checker](check_finite_gap.py) independently expands the certificate, checks the two-site comparisons including the extra minimizer, and verifies both gaps. Run `python3 -B check_finite_gap.py` with Python 3.10 or later and assertions enabled.
