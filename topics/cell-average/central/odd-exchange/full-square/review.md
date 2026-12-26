# Independent check of the full-square odd calculation

26 December 2026 UTC. Agent-assisted mathematical and computational review by the coordinating agent, separate from the agent who developed this test. The review was directed. It covers the [partial theorem](sign.md) for odd half-degrees 33 through 255. There is no Lean or Rocq verification.

## 1. Scope and a correction to the weight interval

I checked [Cui, Ding and Wu, arXiv:2212.05045v1, Lemma 3.20 and (3.47), pp. 16–17](https://arxiv.org/pdf/2212.05045v1#page=16), and [Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20). The conclusion for the ordinary total-degree space includes attainment, as well as equality of infima. Both degrees $4m-2,4m-1$ use square roots of degree at most $2m-1$. Reflection averaging deals with the larger degree. The proof uses the published source's normalization via [Section 1 of the exchange calculation](../exchange.md#1-from-the-original-question-to-two-even-rows).

The first draft checked a weight interval containing $[1/4,1]$. It relied on the [other construction](../../../strip.md) below $1/4$. I found a gap here. [Theorem 1 of the continuation proof](../../path.md) would imply a simultaneous zero somewhere **before** a failing value of $t$. That zero could be below $1/4$, even if the original claim were true throughout that smaller interval. The two constructions have different node sets. The revised calculation separately checks $[0,1/4]$ for the same polynomial and the same continuation as on the first interval. No appeal to changing the rule during continuation is now necessary.

## 2. Independent algebra checks

I used the earlier exchange proof through (9). Its transfer identities apply before sorting the coordinates. The paired numerator can be expanded directly in the original order, with zero tilts, including at $x=0$ by polynomial extension. The top correction in (7) remains present, even with zero tilt. For $l\ge i$ the factor $U_j$ annihilates the divided difference of $S_r$ under the one-variable modified integral, since $r-1<j$. For $l<i$, (7) instead produces the corner term. To check the latter, use the reproducing sum for $r_i$ from the exchange proof and write

$$
\sum_{l<i}h_l^x T_{il}
=A_i\big[(\mathcal D_x S_i)r_i-S_i\thinspace \mathcal D_x r_i\big]
=2i A_i(D_i r_i-W_i\thinspace \mathcal D_x r_i).
$$

Here $r_i$ without an operation denotes its value at the test coordinate. In the second equality the two products involving $r_i$ cancel by the stated formula for $S_i$. The endpoint identity used in the exchange proof gives $-2iA_i f_x(W_i(1)-W_i)$. Subtraction of (9) leaves the coefficient $2jV_j$ by (2) there. The $l=0$ term involving $D_0$ is proportional to $P(x,y)$ and vanishes. This gives (1) of the proposed proof. Neither division by $P_N$ nor positivity away from a simultaneous zero is required for this implication.

I checked the separate degrees by induction in (4) of the exchange proof. For example, the terms with $l\ge i$ have second degree at most $m-j+r\le m$. The factors $f_x,f_y$ in the endpoint term each have squared degree $m$. Including the factors of $G$, the total separate bounds are $3m-2,m$. The [direct moment tests](moments.py) retain the off-node terms, as required when the proposed spectral value is arbitrary.

## 3. Continuum check

The two sums in (2) follow from (12) and the top coefficient in (1) of the exchange proof. In bounding them I checked that the largest inner $B_{m-1}$ equals $M-N$ and the largest inner $C_{m-1}$ is smaller. Thus the denominator differences with the bound $T=4N/(4N-1)$ are positive even after reducing $M$ by 5. The root count on the circle of radius 5 is uniform for $|t|\le T$. A multiple root would contradict that count. In the small-weight mode the code divides both numerator and denominator of each $v_j$ by $t$ before evaluation and restores the factor in $G$, $S$ and the pure terms. The lower bound for the modified top coefficient after division by $h$ is positive. This removes the singularity at zero.

For the strip bound on $G/\gamma$ one can start with $p_m(y)$, then add the interior terms with factors

$$
S_j(y)W_i(x)-C_j W_i(1)p_m(y)
$$

and the top term with factor $S_m(y)-M p_m(y)$. This uses $G(1,1)=\gamma$. Their absolute costs give precisely the two allowances beyond 1 in `strip`. The transfer states are contractions for the real spatial arguments used in bounding the complex weight strip. In the estimate for $D_l^\ast$, rewrite $(z-C_l)/(z-B_{l-1})=1-2l/(z-B_{l-1})$. The resulting $1/(2l)$ term and the other two fractions give the claimed majorant. The second coordinate has the corresponding $t$ factors.

I checked the two Fourier tails, the triple product of endpoint interpolations, and the constants in (5). At the limiting spacings the multipliers of the fourth differences are below $.92894$ and $3.14410$, respectively. The index classes containing at least one tail have $27-8=19$ members. Their positive coefficient bounds allow the maximum of each full mixed difference on the grid. In the other eight classes a negative value at a vertex costs at most the linear interpolation weight times $(2/3)$ for each first difference. Thus the signed local estimate and the absolute tail estimate can be used simultaneously.

## 4. Implementation and reproduction

I checked the stored Legendre derivative sums, rotations and error caps against the transfer recurrences. The last group of eight samples may contain unused positions. The input arrays reserve that space and the final store uses only valid entries. With contraction disabled, induction through the two running sums gives the positive absolute comparison used for the grid errors. The reflected five-slice buffer includes all positions used in each difference, including the two final evaluations after the weight loop.

Use Apple Clang 21.0.0 on arm64 macOS or an implementation meeting [Section 4](sign.md#4-arithmetic-and-reproduction), with C++20, assertions and Python 3.10 or later. From this directory run

~~~sh
clang++ -std=c++20 -O3 -ffp-contract=off proof.cpp -o /tmp/odd-full-square
/tmp/odd-full-square 17 128 small > /tmp/odd-low.txt
cmp small.txt /tmp/odd-low.txt
/tmp/odd-full-square 17 128 > /tmp/odd-high.txt
cmp results.txt /tmp/odd-high.txt
python3 -B moments.py
python3 -B audit.py
~~~

The two comparisons should be silent on the reference platform. A different platform may produce different rounded output. Check the arithmetic assumptions, assertion status and actual margins before using its results.

The [additional audit](audit.py) uses rational arithmetic for the disk hypotheses at each order and the two Fourier and difference estimates. In the trigonometric estimate it uses $\pi<355/113$, an odd Taylor truncation in the variable $x^2$ for the cosine lower bound, and the monotonicity from (5). The positive exponential series gives the lower bounds in the Fourier estimate. The audit also checks index coverage, grid dimensions and consistency of the rounded margins. It does not infer a continuous bound from the logs alone.

The 45 direct moment comparisons passed. The expected audit output is

~~~text
results.txt 11435 901380983 0.04501085
small.txt 1904 145082896 0.44060618
~~~

I reviewed `proof.cpp` with SHA-256 `50889eeeb3f06aeed62e79633decb6f50c7dd5f4c295346f422e030710e71f74`.

**Verdict.** The corrected proof passes this review, subject to the stated arithmetic assumptions. I rebuilt the revised program and ran both modes for all 112 orders. Each complete output matched the corresponding recorded log byte for byte. The rational audit gave the displayed counts and margins. The remaining odd half-degrees between 255 and 8191 are outside this calculation.
