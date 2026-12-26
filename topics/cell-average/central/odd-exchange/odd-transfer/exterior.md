# Telescoping the even Legendre indices

Use [the normalized determinant (1)](README.md#2-angles-and-normalization) and [the ordered estimates](ordered.md). This section treats $249\le R\le8192$, $1\le S\le\min(R,1024)$, with the final envelope tested on the rectangles stated in the README. Both letters are radii. The row tilt is zero. The method follows the [even telescoping estimate](../../explicit/sharpen/mixed.md), but here it is the state at an even Legendre index that must telescope.

## 1. Coefficient variation

Because the row tilt is zero, the row transfer starts at $(1,0)$. For an appropriate linear combination $p_k$ of the two Legendre solutions, this transfer at index $k$ is $(v^2p_k',kvp_k)$. This follows from [the transfer recurrence (1)](../../explicit/transfer.md#1-propagation) and the nonzero Wronskian. In particular,

$$
\Theta_j^y=\lambda_j(p_{2j-1}-p_{2j+1}),
\qquad \lambda_j=\frac{2j(2j+1)}{4j+1},
\qquad |p_k|\le\frac{\tau(R)}{R\sqrt{k/N}}.
$$

The last estimate uses [the component bound](ordered.md#1-transfer-and-coefficient-bounds). Set $c_j=2\epsilon\kappa_j\lambda_j$, $g_i=z/w_X-B_{i-1}$, $i=m-j$. Then $c_j\le k_0(1+.5e_h)$ with the notation there. We also have

$$
\left|c_{j+1}\frac{g_i}{g_{i-1}}-c_j\right|\le c_j(1/i+1/j)
\qquad (i\ge2).
\tag{3}
$$

Indeed divide the expression before subtraction by $c_j$. Its two factors are

$$
\frac{4i-3}{4i+1}\frac{z-w_Y C_j}{z-w_Y C_{j+1}},
\qquad
\frac{\lambda_{j+1}}{\lambda_j}\frac{z-w_X B_i}{z-w_X B_{i-2}}.
$$

Taking the extremal gaps at $z=M$ and unit weight bounds the first factor between $1-1/i$ and $1+1/((4i+1)(i-1))$. Use $M-C_j=i(2m+2j+1)$. For the second, the gap ratio is between $(j-.5)/(j+1.5)$ and one by $M-B_i=(2j-1)(m+i+1)$. Also $1+1/(j+.5)\le\lambda_{j+1}/\lambda_j\le1+1/j$ by substitution. Thus this factor lies between $1-1/j$ and $1+1/j$. Multiplying and using $2i\le(4i+1)(i-1)$ proves (3).

## 2. Boundary and tail

Put $K_\ast=\lceil m/R\rceil$, $J=m-K_\ast$. Write $Y_i=W_i'$ for the corrected column, and $n_b=\nu(S)$. The first mixed term of (1) equals

$$
\frac{t}{w_Y}\sum_{j=1}^{m-1}c_j(p_{2j-1}-p_{2j+1})Y_i.
$$

The prefactor is at most one. We telescope only through $j=J$. The initial contribution is $c_1p_1Y_{m-1}$ and the final one is $-c_Jp_{2J+1}Y_{K_\ast}$. The intervening sum is

$$
\sum_{j<J} p_{2j+1}\left[
\left(c_{j+1}\frac{g_i}{g_{i-1}}-c_j\right)Y_i+c_{j+1}\Delta_i
\right],
\quad
|\Delta_i|\le 2\epsilon\frac{S n_b}{l}
\left(1+\frac1{4i-2}\right)T_b .
\tag{4}
$$

Here $\Delta_i=Y_{i-1}-(g_i/g_{i-1})Y_i$. Use [the corrected-column recurrence](../oddshift/projection.md#2-matching-the-terminal-vectors) and $g_i/g_{i-1}\le1$.

The initial, final and omitted contributions together cost at most

$$
\frac{6.1\sqrt E\thinspace  S n_b+1.27(W_1+W_2)}{R},
$$

where

$$
\begin{aligned}
W_1 &=n_b\min(1.17 S\log R,\ \tau(S)\sqrt R+2.1/S),\\
W_2 &=n_b\min(1.17 S(1+\log R),\ 2\tau(S)\sqrt R+2.1/S).
\end{aligned}
$$

Indeed $c_1\le2.51$, $\tau(R)<1.003$ and $|Y_{m-1}|\le1.17 S n_b\thinspace 2\epsilon/(1-2\epsilon)$. For the final term $1/R\le K_\ast/m\le1/R+2E<.0043$. Here $c_J\le1.252$, so the coefficient times the scaled value bound satisfies $c_J\tau(R)/\sqrt{2J/N}<1.27$. Apply the two alternatives of $W$ in the [ordered table](ordered.md#1-transfer-and-coefficient-bounds) to get $W_1$. For $i<K_\ast$, $l<1/R$, $\kappa_j<1.27$ and $|\Theta_j^y|\le1$. Bound $2\epsilon\sum_{i<K_\ast}|Y_i|$ by integrating either decreasing majorant $1.17 n_b S\log(1/l)$ or $n_b(\tau(S)/\sqrt l+2.1/S)$ from zero to $1/R$. This gives $W_2/R$. The combined bound is `tail` in [profile.cpp](profile.cpp).

## 3. Interior telescope steps

Equation (3) bounds the first part of (4). For the second part use

$$
c_{j+1}\le1.001(1+e_l)(1+e_h)(1+.5e_h),
\qquad \frac1{4i-2}\le.667e_l .
$$

Indeed $l\ge4\epsilon$, so $1+.5\epsilon/(l-2\epsilon)\le1+e_l$. Also $(1-\epsilon/(h+2\epsilon))^{-1}\le1+e_h$. Thus the intervening sum is dominated by the $2\epsilon$ average over $j<J$ of

$$
\frac{1.003}{R\sqrt h}\left[
k_0(1+.5e_h)(W/h+W/l)+
1.001(1+e_l)(1+e_h)(1+.5e_h)(1+.667e_l) S n_b T_b/l
\right].
$$

Use the same intervals in $u_0$ as in [the ordered estimate](ordered.md#3-keeping-the-index-order-in-a-positive-integral). When $j<J$, every point of the corresponding interval satisfies $1-u_0\ge K_\ast/(m-1)>1/R$. Hence `data` can skip this cost for panels with $R(1-u_0)$ uniformly below one. The implemented comparison uses the upper endpoints and allows an extra $10^{-8}$ for rounding.

Finally the second mixed term in (1) is bounded by the $2\epsilon$ average of $1.007 k_0(D/h) X_n$ since $t/w_X\le1$ and $\beta\le1+50E$. These two contributions are `mix` in `data`. Applying the pointwise panel bounds and adding the ordered remainder gives the exterior cost in Theorem 1.
