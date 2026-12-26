# Independent review of the radial comparison

Agent-assisted mathematical and readability review, 26 December 2026. **Pass for [Theorem 1](README.md)** in both orders. I found no mathematical gap requiring a change in the estimates. The review covers [transfer.md](transfer.md), [mixed.md](mixed.md), [leading.md](leading.md) and [check.py](check.py) with the projection and localization dependencies at `83651d38fb49ef66b06815412a7175cb57becba5`. No Lean or Rocq verification. The sign of the radial integral and the full conjecture are outside this verdict.

## 1. Domain and application

The first estimate holds for independent $0<\delta\le6$ and $0<t\le1$. The second uses the secular equation. I checked that the separate lower bound on $\delta$ in the [complex interpolation argument](../compact/analytic.md#1-which-quantity-to-continue) is unnecessary here. Only its conventions for the two extensions are used. In particular the first order uses $g(r)/r$ both in the last column and in the mixed columns. The second uses $f(s)$. At $G=0$ these two multipliers agree.

At a possible simultaneous zero $Q=G=W_e=0$ in the open positive quadrant, [localization](../sharpen/README.md) gives $1<Nu,Nv<512$ for the orders of this theorem. Since $N\sin(513/N)>512$ and sine increases in this range, $A=N\arccos s$ and $B=N\arccos r$ both lie in $(1,513)$. Also $r>1/2$, so sorting the angles agrees with sorting the radii. Either identity of the [projection](../projection.md) applies on the diagonal. The [effective bend estimate](../../effective-even/horizontal.md#1-coefficients) gives $0<\delta<6$. The projection forces $Y_N=0$ at the simultaneous zero, including when $p$ or $\beta$ vanishes. The node equations $Q=G=0$ alone do not assert this vanishing.

Consequently a uniform lower bound of $.074$ on $1+tI/\Lambda(t)$ in the applicable orders would exclude these simultaneous zeros for $N\ge2^{22}$. This is a conditional implication.

## 2. Transfer and terminal data

I derived the exact backward step by treating the diagonal contraction as the unperturbed evolution. Each term with $k$ rotation insertions has a fixed sign at each of two possible matrix positions. The multiplying factors lie between $(j-1)/j$ and one since they use a subset of the consecutive diagonal ratios. This also holds for each term of the symmetric split step. Subtracting the weighted averages gives the factor $1/j$ in the high-order error, with no factor of two. The integrals have a common summable bound $\theta^k/k!$ down to the first step.

At $j=1$ only the top row is compared. The exact and split linear terms there both equal $(0,-\theta/2)$. The full discrete product to zero has vanishing second row before conjugation. Its first row is $(P_k,-wP_k'/k)$ by the Legendre recurrence. Undoing the rotations in this row therefore costs at most $(\theta/2+\theta^2/8)|V_k|$. The corresponding row of the continuous transfer is $(p_c,-q_c)$ by invariance of $p_c H-q_c Q$. Bounded $H$ makes $Q=O(x(1+|\log x|))$ at zero by integration of $(Q/x)'$.

For the weighted estimate the relevant discrete subproduct ends at $j$ and starts at $k$. The norm bound $\sqrt{j/k}+1.83/\sqrt{kw}$ uses only [transfer (2)](../transfer.md#1-propagation) and contraction. When $jw<1\le kw$, contract from $\lceil1/w\rceil$ and use $y(2y+1)/(2y-1)\le10/3$ on $[1,2]$. For $kw<1$ contraction suffices. Thus no large-radius hypothesis from the earlier mixed-sum proof enters. The linear, quadratic and rotation costs after weighting are below $.322,.085,.706$, respectively. The unweighted rates $1.07\theta$ and $.68\theta$ follow by summing from $j=k+1$ and $j=2$, respectively, including the separate quadratic error at $j=1$ for the regular row.

The terminal scalings are exactly those of the projection, with the column residual scaled by $b/N^2$. For $t$ near zero the lower bound $L_\ast^2\ge B^2/(B^2+4)$ avoids division by $t$. For $t=1$ the additive term $\delta v/N$ in the vertical component remains in the error. The bound on the direction change follows from

$$
\Vert x-y\Vert ^2=(\Vert x\Vert -\Vert y\Vert )^2+\Vert x\Vert \Vert y\Vert \left\Vert \frac{x}{\Vert x\Vert }-\frac{y}{\Vert y\Vert }\right\Vert ^2
$$

for nonzero real vectors. There are two uses of the direction in the first residual, one in the scalar product and one in the perpendicular vector. Both fit the $2.5\eta$ allowance. The explicit bend gives $e\zeta K_{\mathrm{bend}}/\delta\le1.501$. Inserting $u^2,v^2\le.252\epsilon$ in the formulas for $X$ and $M_f$ gives (7) of the transfer proof even at arbitrarily small positive $\delta$.

## 3. Mixed terms and quadrature

I checked the grid shifts $h=2i\epsilon$ and $l=(2j+1)\epsilon$, including the distinct indices $j-1$ in the coefficient and $j$ in the column. The ratio $P_i/J$ can drop by $\epsilon/l$. The numerator factor $1-\epsilon/(2l)$ reduces the excess of its reciprocal to at most $.75\epsilon/l$ since $l\ge3\epsilon$. The remaining coefficient bounds use $h\ge2\epsilon$. The shifted row derivative uses $h+\epsilon\le1.5h$. Taking the limit of [the odd Legendre bound (5)](../transfer.md#2-the-usual-solutions) along odd indices gives the needed $.8/\sqrt{ax}$.

The short-end cancellation survives discretization. Multiplying the column recurrence at $k$ by $P_{k-1}$ gives a difference of consecutive weighted values. After extracting the common $W^2/b$, the residual uses the transferred height at $2k-1$ with factor $(4k-1)/(2k(2k-1))$. This is exactly $(2\epsilon/x_k)(1-1/(4k))$. The intervals from $k=j+1$ to $m$ cover $[l,1]$ once. In the continuum $K Z_E$ vanishes at one in either order, even when $K(1)=0$. Thus its integral formula involves no unknown boundary value. In the discrete first order, Cauchy–Schwarz applied to $(tr,dv/N)$ and $(v/r,1)$ bounds $v(t+d/N)$ by $L_N/r$. This verifies the endpoint allowance independently of $d$. Using $h\le1/2$ and $bh\le1$ gives a short-end cost below $50\sqrt b\thinspace \epsilon$.

The centered cells fill $[\epsilon,1-2\epsilon]$. For the increasing logarithmic sums the right intervals end at $1-\epsilon$. The coefficient and quadrature bounds use $|f|/h\le80(1+\log(1/l))$, which is integrable at both ends. The midpoint error is bounded by $\epsilon$ times the integrated absolute derivative on each cell. I checked both differentiated columns, including the term $4/h^2$ in $Z_C'$ paired with $|D|\le h^2/2$. Adding the stated rounded costs gives

$$
120L^2+3073L+19155
$$

after division by $\epsilon$. This fits the mixed estimate. Also $2.6\pi M_A+6M_C<25$ because at most one terminal norm bound exceeds one.

## 4. Leading terms and secular root

Writing $\chi=\rho d/\delta$, the contribution from the vertical leading scalar after subtracting $\rho$ and dividing by $\delta$ is at most

$$
\chi\left(\frac{2\epsilon^2}{L_N}
+\frac{2\epsilon^2+.127\epsilon}{L_N^2}\right)<\epsilon .
$$

This uses $\delta/d\le1$ and $(1-t)/d\le2\epsilon^2$. It covers $1-t$ of order $N^{-2}$ and also $t=1$, where $\rho=1$. I checked the first-degree identities by the step from one to zero. In the first order the last column cancels the term with $\beta sp$ to the stated accuracy. In the second order the exact bracket has factor $sp e(1-h_{\mathrm{bend}}v^2)\zeta K_{\mathrm{bend}}u^2$. Both orders fit $5000\delta\epsilon$.

In the [secular sum](../../even-axis/horizontal.md#1-the-two-competing-oscillations) the terms with indices $m$ and zero give the coefficients of $1$ and $\rho$, respectively, after multiplication by $\delta$. The interior limit simplifies to $2th/((1+h)^2(1-tl^2))$. In the factored expression the first factor decreases with $h$ and the second increases, with the second constant one when $t=1$. Each has variation at most one. This avoids any uniform derivative assumption at $h=0$. The denominator shifts give the ratio error $\epsilon(13+4/l+1/h)$, so adding the variation and omitted intervals costs at most $(20+5L)\epsilon$. The lower bound $\Lambda(1)>.358$ then gives $1-I_N'>.357$. Combining the two comparisons gives the stated normalized constants.

## 5. Reproduction and readability

Run these commands from this folder with Python 3, its standard library and assertions enabled.

~~~sh
python3 -B check.py
python3 -B review/margins.py
python3 -B review/identities.py
~~~

All passed with Python 3.13.5. The first gives a rounded normalized bound of $0.073179727$ at $2^{22}$. The [additional margin checks](review/margins.py) cover scalar, direction, denominator and endpoint inequalities. The [identity checks](review/identities.py) differentiate the two Legendre recurrences directly, holding the shift fixed. They compare these values to the backward transfers, both columns, the short-end recurrence, leading identities and secular summands for 60 rational inputs in both orders at $N=7,17,47$. These small orders test algebra only.

The split into transfer, mixing and leading terms is effective. The key motivations are the singular first step, cancellation at the terminal column and the transition near equal weights. Two clarifications help readers apply the estimate. The improper endpoint convention is useful for every $t$ since $K(1)=0$ throughout the second order and $J(1)=0$ throughout the first. The localization argument in Section 1 above explains why the angular domain covers every possible interior simultaneous zero in the stated range.
