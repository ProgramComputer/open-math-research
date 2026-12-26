# The real radial test above 513

Use [the radial integral (1)](../../explicit/limitgap/README.md#1-the-radial-integral) in the order of [Theorem 1](README.md). We prove the following estimate independent of the radial certificate.

**Lemma 1.** For $a\ge513$ and $1\le b\le a$ one has $|I|<.32$.

The second summand in the integral has a small ordinary derivative. The first summand may involve a small column angle, in which case we need cancellation from the row. Integrating the row equation by parts leaves a derivative of the corrected column. This derivative has a simple formula because the correction was chosen to vanish at its terminal end.

## 1. The two estimates

Set $h+l=1$, $J=(1-w_Y h^2)/2$, $K=(1-w_X l^2)/2$, $\kappa=l/(2JK)\le1/h$. Write $q=\log(1/l)$, $F=\log a$, and

$$
T_c=\sqrt{(2c+1)/(2c-1)},\quad
M_c=\sqrt{1+4/c^2},\quad
\eta=\min(1,.8 T_b/\sqrt b).
$$

Here $T_c$ is a scalar bound. We have $|R|\le M_a$, $|C|\le M_b$ and $|E|\le\eta$ for the radial terminal vectors. For each angle $c\ge1$ and terminal vector $V$,

$$
|Q_V(h)|\le T_c\sqrt h\thinspace |V|,\qquad
|H_V(h)|\le(\sqrt h+1.83/\sqrt c)|V|.
$$

Indeed let the grid refine at fixed $c$. The discrete estimates in [the sharper transfer proof (2)](../../explicit/sharpen/mixed.md#1-transfer-and-derivative-estimates) pass to the limit by the symmetric step proof in [transfer Lemma 1](../../explicit/limitgap/transfer.md#1-a-symmetric-step). For each fixed angle one can take the grid sufficiently fine that the error terms there tend to zero. The first bound follows by multiplying the value estimate there by $kw$. Take $c\downarrow1$ by continuity for the threshold. Likewise transfer (4) in [the Legendre bounds](../../explicit/transfer.md#2-the-usual-solutions) gives $|(J_0(c),J_1(c))|\le\min(1,.8T_c/\sqrt c)$, proving the estimate for $E$ by its projection formula. Passing to the limit along odd derivative indices in [the derivative bound (3)](../../explicit/sharpen/mixed.md#1-transfer-and-derivative-estimates) gives $|D(h)|\le.91\sqrt h/a^{3/2}$.

For the term $I_2=\int\kappa D Z_C$ this yields

$$
|I_2|\le\frac{M_b}{a}\left(.91\pi T_b b/\sqrt a+4.64\right).
\tag{1}
$$

Use $|Z_C|\le M_b(b T_b/\sqrt l+2/h)$. For the second part integrate $2\min(h^2/2,.91\sqrt h/a^{3/2})/h^2$, splitting at $1/a$.

For $I_1=\int \kappa H_R Y$ write

$$
H_R=-(h/a)(Q_R/h)',\qquad
\frac{(h\kappa Y(l))'}{h\kappa}
=\left(\frac1h-\frac1l+\frac{w_Y h}{J}-\frac{2w_X l}K\right)Y(l)
+\frac{b H_E(l)}l .
$$

Here differentiation is in $h$ after substitution, using [the damping formula (2)](../../explicit/limitgap/README.md#1-the-radial-integral). The coefficient of $Y$ has magnitude at most $1/h+1/l$ since $w_Y h/J\le1/l$, $w_X l/K\le1/h$. We have

$$
|Y|\le\eta\min(b q,T_b/\sqrt l+2/(b h)).
\tag{2}
$$

Thus at zero $\kappa Y Q_R$ tends to zero. Integrate by parts up to $h_{\ast}=1-1/a$, estimating the remaining tail directly by contraction. Since $T_a M_a<1.003$,

$$
|I_1|\le\frac{1.003}{a}(8.6+U_2+U_3+U_4)
\tag{3}
$$

where

$$
\begin{aligned}
U_2&=\eta\min\left(b(F^2/2+3.1), T_b(2\sqrt a+5.2)+4(F+1.83)/b\right),\\
U_3&=1.004\eta\min\left(b(2F+1),3 T_b\sqrt a+8/b\right),\\
U_4&=\eta\left(\pi b+1.83\sqrt b\log(4a)\right).
\end{aligned}
$$

Here are details of each cost after removing the common $1.003/a$.

* The integral with $Y$ costs at most $\int_0^{h_{\ast}}|Y|/(h^{3/2}l)$. On $h\le1/2$ use $q\le h/\sqrt l$, giving $2b\eta$ for $b\le2$. If $b\ge2$ apply this argument only to $1/b$, costing $2b\eta/\sqrt{b-1}$. From $1/b$ to $1/2$ the second estimate in (2) costs at most $\eta\sqrt b(2T_b+8/3)$. Indeed $(hl)^{-3/2}$ has antiderivative $2(\sqrt{h/l}-\sqrt{l/h})$, and $1/l\le2$ for the other part. The sum is below $8.6$ since $\sqrt b\thinspace \eta\le.8T_2$ for $b\ge2$.
* On $1/2\le h\le h_{\ast}$ the same integral costs $U_2$. Use $h^{-3/2}\le1+3.66l$ by convexity, then integrate the two bounds in (2) separately. In particular $3.66\int_0^{1/2}\log(1/l)\thinspace dl<3.1$.
* The upper boundary term costs at most $|Y(1/a)|/\sqrt{h_{\ast}}$ and the tail at most $a\int_0^{1/a}|Y(l)|\thinspace dl/h_{\ast}$. Both together cost $U_3$ by (2) and $h_{\ast}^{-1}<1.004$.
* The last integral costs at most $b\int_0^{h_{\ast}}|H_E(l)|/(\sqrt h\thinspace l)\thinspace dh$. Apply the height estimate and $\int_0^{h_{\ast}}dh/(\sqrt h\thinspace l)\le\log(4a)$ to get $U_4$.

## 2. Uniform arithmetic

For fixed $b$ the bounds in (1) and (3) decrease with $a$ starting at 513. For each interval $p\le b\le r$ in the table use $a=513$ in the bounds, $T_b\le T_p$, $M_b\le M_p$, $\eta\le\min(1,.8T_p/\sqrt p)$, $b\eta\le.8 T_p\sqrt r$ and $\sqrt b\thinspace \eta\le .8T_p$. The last range also covers $b>513$. There take only the second alternatives of $U_2,U_3$, and use $b\le a$ in the other terms before evaluating at $a=513$.

| Range of $b$ | Upper bound for (1) plus (3) |
|---|---|
| 1 to 2 | .23 |
| 2 to 4 | .22 |
| 4 to 8 | .20 |
| 8 to 16 | .16 |
| 16 to 64 | .16 |
| 64 to 128 | .17 |
| 128 and above | .31 |

The [arithmetic check](check.py) verifies the bounds using rational upper enclosures. They prove Lemma 1.
