# Bounding the inner determinant

Use [the exact identity (2)](projection.md#1-the-exact-determinant-at-a-joint-node). We prove $|\mathcal R|<.021$. The order of the two indices matters. The first part of the inner determinant uses $k>j$ in the row, so the large factor $1/h_k$ is at most $1/h$. In the second part $k<j$, and a regular derivative offsets this factor.

## 1. Elementary bounds

Write $U=a^{3/2}\le750000$, $V=b^{3/2}\le33000$, $\ell_i=2i/N=l$, $h_j=2j/N=h$, and $P=1+L$ locally in this section. Put

$$
X_i=\frac{N^2 |D_i|}{B_X^{\ast}},\qquad Y_j=\frac{N^2 |E_j|}{B_Y^{\ast}},\qquad r_i=|R_i|.
$$

From (2) of the [coefficient estimates](coordinates.md), the bound on $\delta$ and the coefficient estimates of angular Lemma 2, for all $1\le i,j<m$, $i+j=m$,

$$
r_i\le16\epsilon(1/l+1/h),\qquad 0<V_j\le8/j.
\tag{1}
$$

For the first inequality use the bound before exchange as in [the angle proof](coordinates.md#2-a-lower-bound-for-both-angles). For the second use $V_j=2\epsilon\delta\kappa_j$ and $\kappa_j\le2.51/h$ in [the mixed comparison](mixed.md#1-the-discrete-integrand).

We use the following absolute bounds.

$$
\begin{aligned}
X_i&\le5(V(1+\log(1/l))+1/h),\\
Y_j&\le5(U(1+\log(1/h))+1/l),\\
|W_i'|&\le\min(3\sqrt{h/l},5P),\\
|S_j(y)|/N^2&\le\min(.75h^2,1.2\sqrt h/U),\qquad
|U_j(y)|\le 1+2.4/(Ul).
\end{aligned}
\tag{2}
$$

For the first two, at angle $c$ the discrete transfer from a unit terminal vector satisfies

$$
|Q_k|/(k\epsilon)\le1.83\sqrt c(1+\log(N/k)).
$$

Indeed when $k w_0\ge1$ use [transfer (2)](../../explicit/transfer.md#1-propagation), with $w_0=\sin(c/N)$. Otherwise take $k_0=\min(N,\lceil1/w_0\rceil)$. At $k_0$ the norm is at most $1.74/\sqrt c$, since $k_0 w_0\le1.001$ and $Nw_0/c\ge1-.043\epsilon$. For the remaining steps use contraction and $|Q_{d-1}|/(d-1)\le|Q_d|/d+w_0|H_d|/d$. This gives the stated logarithm. Now use [the first formula of (3)](projection.md#2-matching-the-terminal-vectors) on each axis with $M_R,M_C\le2.24$.

For $W_i'$ the direct formula and [transfer (3)](../../explicit/transfer.md#1-propagation) give $\eta(2.5/\sqrt l+2.01/(bh))$. The logarithmic bound on $Q_k$ also gives $\eta(1.83\sqrt b\thinspace P+2.01/(bh))$. The recurrence (4) of the projection gives $1.17 b\eta\log(1/l)$ because the ratio of denominators is at most one and $1+1/(4p-2)\le1.17$ for $p\ge2$. Split at $bh=3$, using $\sqrt b\thinspace \eta\le1.42$ and $\log(1/l)\le h/\sqrt l$ on the small side, to get $3\sqrt{h/l}$. To get $5P$ use the second bound when $bh\ge1$. Otherwise use the recurrence with $b\le2$, or $\log(1/l)\le2h$ if $b>2$.

For $S_j$ use $C_j/N^2\le.75h^2$. Also the [derivative argument in (3)](../../explicit/sharpen/mixed.md#1-transfer-and-derivative-estimates) holds for even $k=2j$ using the [even energy bound](../../axis/finite/tail.md#1-coefficients-and-wave-bounds). When $kw_0\ge1.35$ it gives $.91\sqrt{k+1}/w_0^{3/2}$. Below this threshold the derivative bound $k(k+1)/2$ yields normalized cost $(1.35)^{3/2}\sqrt{1.5}/2<.97$. Thus $|S_j|/N^2\le.97\sqrt{1.5h}/(Nv)^{3/2}\le1.2\sqrt h/U$. Finally use $U_j=((z-w_Y C_j)p_j+w_Y S_j)/(z-w_Y B_{j-1})$ with denominator at least $N^2l/2$.

## 2. Summing with the correct index restrictions

Unweighted sums over the inner indices obey

$$
\sum r_i\le16P,\qquad
\sum r_i/l,\ \sum r_i/h\le9N,\qquad
\sum r_i/(lh)\le18N .
$$

Indeed $\sum 1/h^2\le N^2/2$, $\sum 1/(lh)\le NL$, and $1/(lh)=1/l+1/h$. The row sums satisfy

$$
\sum_{k=1}^{m-1}V_k |W_{m-k}'|\le24\pi,\qquad
|W_i'|\sum_{k>j}V_k\le24 .
$$

For the first, sum $24/\sqrt{k(m-k)}$ by convexity. For the second use $\sum_{k>j}1/k\le\log(1/h)\le l/\sqrt h$.

Define

$$
D_1=16 VP^2+(53+22P)N,\qquad
D_2=16 VP^3+(18P+18)N .
$$

Then the preceding sums give

$$
\begin{aligned}
\sum r_i(1+2.4/(Ul))(VP+1/h)&\le D_1,\\
\sum r_i(P+1/(Ul))(VP+1/h)&\le D_2 .
\end{aligned}
$$

Here $V/U\le1$ and $U\ge1$. Hence the single sum with $R_i$ in $\mathcal R$ costs at most $1.001\cdot5\epsilon^2 D_1$.

For the $R_i$ part of $\mathcal I$, the sum is over $p<i$, so $k=m-p>j$. We have $X_i,X_p\le5(VP+1/h)$, and $|H_k|/B_Y^{\ast}\le 2.24 V_k$ by contraction. Thus by the two row bounds and (1) of the projection the cost is at most

$$
1.001^2\cdot 2.24\cdot5(24\pi+24)\epsilon^2 D_1 .
$$

For the $R_p$ part interchange the summation indices, now $p>i$, $k<j$. With $s_k=|S_k(y)|/N^2$, this part costs at most

$$
1.001^2\epsilon^2\sum_i r_i Y_j
\left[X_i\sum_{k<j}V_k s_k|W_{m-k}'|
+|W_i'|\sum_{k<j}V_k s_k X_{m-k}\right].
$$

The first inner sum is at most $60/U$ since $s_k|W_{m-k}'|\le3.6h_k/(U\sqrt{1-h_k})$ and $(1/m)\sum(1-h_k)^{-1/2}\le2$. The second is at most $230$. In fact by (1)–(2) it is bounded by

$$
40\left[\frac{1.2 V}U\cdot
\frac1m\sum_k\frac{1+\log(1/(1-h_k))}{\sqrt{h_k}}+.75\right]\le222 .
$$

For the logarithmic piece use $\log(1/(1-h_k))\le h_k/\sqrt{1-h_k}$ and sum $(1-h_k)^{-1/2}$ as before. The $.75$ term uses $s_k\le.75h_k^2$. These bounds give total cost for the $R_p$ part at most

$$
1.001^2\epsilon^2\left[1500 D_2+25\cdot230 P(16 U P^2+9N)\right].
$$

Finally the endpoint $\mathcal E/(A_{\ast}H)$ costs at most $17000\epsilon$. Indeed $|D_0|/A_{\ast}\le2.4b\epsilon$ by (4) of the exchange proof and the norm bound on $(\Theta_0,-xJ_0/u)$, which persists at the last step since the replacement of the zero diagonal multiplier by one is still contractive.

The endpoint denominator can be small. Cancel its second factor before estimating. Since $M-B_{m-1}=N$,

$$
1-w_Y B_{m-1}/z=w_Y(N+D_Y)/z.
$$

By the [terminal estimates](projection.md#1-the-exact-determinant-at-a-joint-node), $|f_y|\le\nu_Y$, $d/H\le1.01(N+D_Y)/\nu_Y^2$ and $1/(w_Y\nu_Y)\le2.24$. Also $\Gamma z=\delta(z-t)/z\le3$. Thus

$$
\frac{|\mathcal E|}{A_{\ast}H}
\le \frac{|D_0|}{A_{\ast}}\frac{1.01\thinspace \Gamma z}{(1-w_X/z)w_Y\nu_Y}
\le 2.4\cdot1025\cdot 1.01^2\cdot3\cdot2.24\epsilon
<17000\epsilon .
$$

Adding these bounds at $N=2^{28}$ gives $|\mathcal R|<.021$. Each cost decreases thereafter, since the log powers are at most three and all carry a factor of at least $1/N$.
