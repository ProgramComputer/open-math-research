# The ordered remainder estimate

Use [the normalized test (1)](README.md#2-angles-and-normalization). In the `data` routine in [profile.cpp](profile.cpp) the two arguments `a,b` are the *radii* $R,S$. For the interior radius computation only, the routine `calc` converts each angle interval into a radius interval using $1\le N\sin(c/N)\le c$ and $N\sin(c/N)\ge .9993 c$ for $c\le513$. The `compare` routine keeps the angles.

## 1. Transfer and coefficient bounds

Use the following functions for $c\ge1$ and $0<q\le1$.

$$
\begin{aligned}
T(c,q)&=\min(1,\sqrt{q+3.36/c}),\qquad
\tau(c)=\sqrt{(2c+1)/(2c-1)},\\
\nu(c)&=\min(1,.802\tau(c)/\sqrt c),\\
Q(c,q)&=\min(T(c,q)/q,\ \tau(c)/\sqrt q,\ 1.83\sqrt c(1+\log(1/q))).
\end{aligned}
$$

For a unit terminal state, with $c=N\sin\alpha$, the backward transfer to degree $k=Nq\ge1$ has norm at most $T(c,q)$. Its second component divided by $q$ has modulus at most $Q(c,q)$. The regular Legendre vector at the terminal index has norm at most $\nu(c)$. These are the [sharper transfer bounds (2)](../../explicit/sharpen/mixed.md#1-transfer-and-derivative-estimates) and [regular vector bound (4)](../../explicit/transfer.md#2-the-usual-solutions). For the first bound square the estimate before its final relaxation in the sharper proof. When $k\sin\alpha\ge1$ it gives $q+2/c$, and otherwise contraction from $\lceil1/\sin\alpha\rceil$ gives $(10/3)/c$. For the logarithmic bound, above that index use $\sqrt{3q}/q\le\sqrt{3c}$. Below it sum the second-component recurrence divided by the index, contracting the state from that index at norm at most $1.83/\sqrt c$, as in [the earlier remainder proof](../oddshift/remainder.md#1-elementary-bounds).

Let $e_h=\epsilon/h$, $e_l=\epsilon/l$. The [coefficient formula](../oddshift/mixed.md#1-the-discrete-integrand) gives

$$
h\kappa_j\le k_0=
\frac{(1+1.01\epsilon)(1+.5 e_l)}{(1-e_h)(1+hl/2)}.
$$

Indeed the radial coefficient is at most $1/(h(1+hl/2))$ by taking both weights equal to one. Also $|R_i|/\delta\le2\epsilon r$ where

$$
r=4.004\frac{(1+.5 e_l)(1+.5 e_h)}{(1-e_l)(1-e_h)}
\max(.125/l+.251/h,\ .125/h+.251/l).
$$

For the latter bound use the expanded difference for $R_i$ in [angular Lemma 2](../angular/uniform.md#1-coefficients-and-choice-of-projection). Its prefactor divided by $\delta$ is at most $1.001(4i+1)(4j+1)/((2i-1)(2j-1))$ by $M-B_i=(2j-1)(m+i+1)$ and $(m+i)(m+j)\ge 2m^2$. The two nonnegative quantities in the difference are bounded by $1/(8i)+.251/j$ and $1/(8j)+.251/i$, respectively.

Write

$$
T_a=T(R,h),\quad T_b=T(S,l),\quad Q_a=Q(R,h),\quad Q_b=Q(S,l),
\qquad
K=\frac{2}{h(1+l)},\quad
K_e=\frac{2}{(h+\epsilon)(1+l)},\quad
J_e=\frac{2}{(l+\epsilon)(1+h)}.
$$

The next table lists nonnegative bounds. Code names refer to the mathematical quantities before replacing their arguments by intervals. In particular `S` in the code is a derivative estimate, distinct from our radius $S$.

| Quantity | Bound | Code |
|---|---|---|
| $w_X N^2\lvert D_i\rvert/B_X^\ast$ | $X=K_e T_b+1.01 S Q_b$ | `X` |
| Same, without the extra endpoint damping | $X_n=K T_b+1.01 S Q_b$ | `Xn` |
| $y w_Y N^2\lvert E_j\rvert/B_Y^\ast$ | $Y=J_e T_a+R Q_a$ | `Y` |
| $\lvert W_i'\rvert$ | $W=\nu(S)\min(1.17 S\log(1/l),Q_b+K T_b/S)$ | `W` |
| $\lvert S_j(y)\rvert/(y N^2)$ | $D=\min(.75 h^2,.97\sqrt{h+\epsilon}/R^{3/2})$ | `S` |
| $\lvert U_j(y)\rvert$ | $U=\min(1,.8/\sqrt{Rh})+J_e D$ | `U` |
| $w_Y\lvert\Theta_j^y\rvert/B_Y^\ast$ | $T_a$ | `ta` |

For the first two entries use [the projected states (3)](../oddshift/projection.md#2-matching-the-terminal-vectors). Their terminal norms after multiplication by the axis weight are at most one. We have $1/x<1.01$ since $S\le1024$ and $N\ge8192$. The scaled denominator $B^-_{w_X}(l)$ is at least $(h+\epsilon)(1+l)/2$, by taking $w_X=1$ in the denominator. The row is identical with the factor $y$ retained on the left, also when its tilt is zero. For $W$ use the same formula and the recurrence (4) there. The terminal vector $E_N^\ast$ has norm at most $\nu(S)$ by the projection of the regular vector. The factor $1+1/(4p-2)$ is below $1.17$ for $p\ge2$, and the right-endpoint sum of $1/q$ costs at most $\log(1/l)$.

The derivative estimate for $D$ uses $|P_{2j}'|\le C_j$ and the [even-index derivative bound](../oddshift/remainder.md#1-elementary-bounds) before replacing $Nv$ by an angle. In detail the energy estimate yields the constant $.91$ when $2jv\ge1.35$. Below that threshold $C_j v^{3/2}/\sqrt{2j+1}\le1.35^{3/2}\sqrt{1.5}/2<.97$. Insert $D$ and the [even Legendre value estimate](../../axis/finite/tail.md#1-coefficients-and-wave-bounds) into $U_j$ in the exchange proof. This proves the table.

## 2. The two ordered sums

We write $\langle g\rangle_{>h}=2\epsilon\sum_{h_k>h}g(h_k)$ where $h_k=2k\epsilon$ ranges over the inner grid. Define the lower sum in the same way. The factor $2\epsilon$ is also used in each outer average.

**Lemma 3.** The normalized remainder is bounded by the sum of

$$
\begin{aligned}
&1.02\nu(R)\left(2.1E^2+S E T(S,E)\right),\\
&3.05\epsilon^2
\left\langle r\left[
XU\left(.34+\langle\kappa WT_a\rangle_{>h}\right)
+UW\langle\kappa X_n T_a\rangle_{>h}
+YX\langle\kappa WD\rangle_{<h}
+YW\langle\kappa X_nD\rangle_{<h}
\right]\right\rangle .
\end{aligned}
\tag{2}
$$

Here $\kappa$ inside the averages denotes the discrete coefficient $\kappa_j$.

**Proof.** Use [the determinant grouping (2)](../oddshift/projection.md#1-the-exact-determinant-at-a-joint-node). For the endpoint term cancel $1-w_Y B_{m-1}/z=w_Y(N+D_Y)/z$ and use $d=F_Y(1-\xi_Y)(N+D_Y)$. Thus its cost in the normalized equation is

$$
\frac{t(z-t)}{z-w_X}\thinspace \beta
\frac{|D_0|}{B_X^\ast}\frac{|f_y|}{B_Y^\ast}.
$$

Here $w_Y|f_y|/B_Y^\ast\le\nu(R)$, and
$w_X|D_0|/B_X^\ast\le 2.1\epsilon^2+S\epsilon T(S,\epsilon)/x$.
For the second inequality contract to index one before using the final rotation with unit second multiplier in [the exchange projection (4)](../exchange.md#3-a-real-projection). The first line of (2) follows since $t=w_X w_Y$, $\beta\le1+50E$ and $x\ge\sqrt{63/64}$.

In the single sum the normalization supplies a coefficient bounded by
$t (H/B_Y^\ast)/(w_X r_X')\le1.02$.
For either part of the inner determinant the coefficient after taking the two estimates $|R_i|\le2\epsilon\delta r$ and $V_k=2\epsilon\delta\kappa_k$ is bounded by $\delta^2/(\sigma w_X w_Y r_X')\le3.03$. The two occurrences of $W$ in the determinant may use corrected values. The $R_i$ part has the other row index $k>j$, giving the two upper sums. For the other part interchange the indices, so $k<j$ and the factor $1/y$ in the estimate for $E_j$ cancels against the derivative $S_k(y)$. This gives the two lower sums. Since $3.05\cdot .34>1.02$ the assertion follows. $\square$

## 3. Keeping the index order in a positive integral

Use the interval $[(j-1)/(m-1),j/(m-1)]$ for index $j$. Its length is at least $2\epsilon$. Thus a sum of positive bounds is dominated by the integral of any pointwise majorant on those intervals. At $u_0$ in this interval put $v_0=1-u_0$. Then

$$
\max(2^{-27},(1-2E)u_0)\le h\le\min(1,u_0+2E)
$$

and the same holds for $l$ using $v_0$. Call these lower bounds $h_0,l_0$ and upper bounds $h_1,l_1$.

The most singular outer products in (2) contain $\epsilon^2$. Keeping both powers until after bounding the denominators matters. The following substitutions in `data` apply pointwise.

1. In `kh` use $e_h\le E/\bar h$ and $e_l\le E/\bar l$, with $\bar h=\max(h_0,2E)$, $\bar l=\max(l_0,2E)$. Use $h_0,l_0$ in the last denominator. In $\epsilon r$ use the same ratio estimates and replace $\epsilon/h,\epsilon/l$ in its final maximum the same way. This gives $E$ times the `r` bound.
2. In $T_a,T_b$ take $h_1,l_1$. In $Q_a,Q_b$ use these height bounds and lower arguments $h_0,l_0$ in the denominators and logarithms. Use $K=2/(h_0(1+l_0))$. In $D$ use $h_1,E$. These substitutions apply to both outer and inner products.
3. For $\epsilon K_e$ and $\epsilon J_e$ use $E$ times `Ke` and `Je`, which have denominators $(\bar h+E)(1+l_0)$ and $(\bar l+E)(1+h_0)$. This follows by maximizing $\epsilon/(\max(h_0,2\epsilon)+\epsilon)$, and similarly for $l_0$. The only products with both damped factors are $XU$ and $YX$. When $u_0\le1/2$, $l_0\ge(1-2E)/2$. Keep the power of $\epsilon$ for $K_e$ and bound $J_e$ by $1.001$ times `Je`, since $(l_0+E)/l_0<1.001$. For $u_0\ge1/2$ reverse the roles. This extra factor fits within $3.05/3.03$ and $3.05\cdot.34/1.02$.

For the inner products use $\kappa_j\le k_0/h$. The quotients $W/h,D/h,X_nD/h$ are bounded by `Wh,Sh,Sxh`. Indeed $\log(1/l)\le h/l$, $D\le.75h^2$ and $KD/h\le1.5/(1+l)$. The `Prefix` entries therefore bound, in order,

$$
\kappa WT_a,\qquad \kappa X_nT_a,\qquad h\kappa X_n T_a,\qquad
\kappa WD,\qquad \kappa X_nD.
$$

The term with $UW$ can also use $U(W/h)\langle h_k\kappa X_nT_a\rangle_{>h}$ since $h_k>h$. This explains the minimum in the reverse traversal in `calc`.

For each outer point the intervals for the smaller indices lie to its left, and those for the larger indices lie to its right, up to endpoints of measure zero. The running sums in `calc` include the full current integration panel on both traversals, so they cover all allowed pairs. No estimate of either unrestricted double sum is needed.
