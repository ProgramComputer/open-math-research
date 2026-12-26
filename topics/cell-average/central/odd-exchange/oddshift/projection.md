# Tilting both terminal rows

Use [the order convention](README.md) and [the two terminal coefficients](coordinates.md). After any exchange the variable $x$ carries the smaller angle and $y$ the larger. Apply the projection in Section 3 of the [exchange argument](../exchange.md) with the following choices on **both** axes.

For the axis $Z$ with weight $w=w_Z$, scaled angle $c$, coordinate $z_0=\cos(c/N)$ and sine $w_0=\sin(c/N)$ put

$$
D_Z=z/w-M,\qquad
k_Z=D_Z w_0/(Nz_0),\qquad
\nu_Z^2=1+k_Z^2,\qquad
\tau_Z=D_Z w_0^2/(N^2 z_0^2),\qquad B_Z^{\ast}=w\nu_Z^2.
$$

Thus $1+D_Z\tau_Z=\nu_Z^2$. The projection identities (4)–(8) of the exchange argument hold for these choices. Their proofs use $\tau_Z$ simply as a scalar at the chosen point. Indeed the terminal rows in the transfer and Wronskian identities are linear in each tilt. Neither its size nor its vanishing is used.

## 1. The exact determinant at a joint node

Use $D_i=D_i^x$, $E_j=D_j^y$ for the projected columns, $H_j=V_j\Theta_j^y+\tau_Y\ell_y\mathbf1_{j=m}$ and $H=H_m$. Also put $A_{\ast}=R_m D_m$, $d=-R_0=N V_m+\ell_y$ as in the exchange proof. The terminal identities there give

$$
\frac{A_{\ast}}{B_X^{\ast}}=\frac{F_X}{w_X}(1-\xi_X),\qquad
\frac{H}{B_Y^{\ast}}=\frac{F_Y}{w_Y}(1-\zeta_Y),\qquad
\frac{dE_m}{H}=\frac{1-\xi_Y}{1-\zeta_Y},\quad
\zeta_Y=\frac{r_Y\tau_Y}{\nu_Y^2}.
$$

Indeed $D_m=\nu_X^2/(N+D_X)$ and $E_m=\nu_Y^2/(N+D_Y)$. To bound $\zeta_Y$ put $p_{\ast}=w k_Z$, $L_Z=(w^2+p_{\ast}^2)^{1/2}$. Then

$$
0\le r_Z\tau_Z/\nu_Z^2=\frac{w r_Z\thinspace  p_{\ast}}{L_Z^2}\frac{w_0}{Nz_0}
\le\frac{3.01}{L_Z}\frac{w_0}{Nz_0}\le \epsilon .
$$

Here $p_{\ast}=[(1-w)M+\delta]w_0/(Nz_0)\ge(1-w)c/2$ by $\tan(c/N)\ge c/N$, so $1/L_Z\le\sqrt{1+4/c^2}\le2.24$. Hence by [Lemma 1](coordinates.md) and its bound on $\xi_Z$,

$$
\left|\frac{B_Y^{\ast}}{H}-1\right|,
\quad\left|\frac{B_X^{\ast}}{A_{\ast}}\frac{dE_m}{H}-1\right|
\le (120+45L)\epsilon,\qquad B_X^{\ast}/A_{\ast},B_Y^{\ast}/H\le1.001.
\tag{1}
$$

In particular the normalizations never vanish for positive weights.

Put $W_i'=W_i(x)-(D_i/D_m)W_m(x)$. The prime designates a corrected value only. Throughout the next display $i+j=m$, $p+k=m$ and $1\le i,p<m$. At a triple we have

$$
\begin{aligned}
0&=1+M_1+M_2+\mathcal R,\\
M_1&=\sum_i V_j W_i'\Theta_j^y/H,\qquad
M_2=\frac{dE_m}{H}\sum_i V_j S_j(y)D_i/A_{\ast},\\
\mathcal R&=\frac{\mathcal E}{A_{\ast} H}+\sum_i R_i D_i U_j(y)/A_{\ast}+\mathcal I,\\
\mathcal I&=\frac1{A_{\ast}H}\sum_{p<i}(D_i W_p'-W_i'D_p)
\left[R_i U_j(y)H_k-R_p V_j S_j(y)E_k\right],\\
\mathcal E&=-\frac{d\Gamma D_0 f_y}{(1-w_X/z)(1-w_Y B_{m-1}/z)} .
\end{aligned}
\tag{2}
$$

To verify this grouping, first take the terms with second index zero in [equation (8)](../exchange.md#4-collapse-of-the-determinant). Their $D_i$ terms give $A_{\ast}H+H\sum R_i D_i U_j+dE_m\sum D_i V_j S_j(y)$. Their $D_0$ terms use the two **actual joint equations**

$$
\sum_{i=1}^m R_iW_iU_j=d U_m,\qquad
\sum_{i=1}^{m-1}V_j W_i S_j(y)=-V_m S_m(y)-\ell_y p_m(y).
$$

The remaining top bracket is $H U_m-(V_m S_m(y)+\ell_y p_m(y))E_m=\Gamma f_y/((1-w_X/z)(1-w_Y B_{m-1}/z))$, as in (11) of the exchange argument. This gives $\mathcal E$. For $i=m,p>0$ use $D_mW_p-W_mD_p=D_mW_p'$ and $V_0=0$. This gives $M_1$ after division. All remaining terms are the displayed inner sum since subtracting the same multiple of $D$ from $W$ preserves the determinant. This argument imposes no sign condition away from the joint nodes.

## 2. Matching the terminal vectors

Write $T_c^N(q)$ for the backward state transfer from degree $N$ to degree $qN$, as in [the even comparison](../../explicit/limitgap/transfer.md). For any terminal vector $V$, denote the two components by $H_V^N(q),Q_V^N(q)$, with angle determined by the axis in use. At even indices $2i>0$ the state $(\Theta_i,-z_0 J_i/w_0)$ of the odd projection is exactly the transfer of $(1,k_Z)$ by two steps at a time. This follows by multiplying the rotation and contraction matrices in transfer Lemma 1, or by applying the row to $(P_{2i},w_0 P_{2i}'/(2i))$. The minus sign on $J_i$ makes the rotation agree with the convention of that lemma.

Normalize the initial vector by $B_Z^{\ast}$. The resulting terminal vector is $(w,p_{\ast})/L_Z^2$. Denote this vector on the row by $R_N$, and on the column by $C_N$. Thus $\Theta_j^y/B_Y^{\ast}=H_{R_N}^N(h)$. Set $W=Nu$ and

$$
E_N^{\ast}=\frac{f_x}{\nu_X^2}(-k_X,1),\quad
f_x=P_N(x)-k_X u P_N'(x)/N .
$$

Here $E_N^{\ast}$ denotes a terminal vector, distinct from the entries $E_j$. With $P_-=B_{w_X}^-(l)$, $P_c=C_{w_X}(l)$ from [the scaled denominators](coordinates.md), define

$$
\begin{aligned}
Z_i^N=\frac{N^2D_i}{B_X^{\ast}}
&=\frac{w_X}{P_-} H_{C_N}^N(l)+
\frac{P_c}{P_-}\frac{W}{lx} Q_{C_N}^N(l),\\
Y_i^N=W_i'
&=\frac{w_X x}{W P_-}H_{E_N^{\ast}}^N(l)+
\frac{P_c}{P_-}\frac{Q_{E_N^{\ast}}^N(l)}l .
\end{aligned}
\tag{3}
$$

The first formula follows from (4) of the exchange proof. For the second take the auxiliary transfer $(L_i,K_i)$ in [angular Lemma 3](../angular/uniform.md#2-a-transfer-that-cancels-the-endpoint-column). With $\lambda=f_x/\nu_X^2$, its components satisfy $\lambda(L_i,-xK_i/u)=-(Nx/u)(H_{E_N^{\ast}}^N,Q_{E_N^{\ast}}^N)$. Substitute into $g_i W_i'=\lambda((1/a_X-C_i)K_i/(2i)-L_i)$, where $a_X=w_X/z$, $g_i=1/a_X-B_{i-1}$. These algebraic identities hold regardless of the relative radii.

We need the recurrence at the end where $h$ is small. With $l_p=2p/N$ it is

$$
Y_i^N=\sum_{p=i+1}^{m}
\frac{B_{w_X}^-(l_p)}{P_-}
\frac{2\epsilon}{l_p}\left(1+\frac1{4p-2}\right)
W\thinspace [xH_{E_N^{\ast}}^N(l_p)-u Q_{E_N^{\ast}}^N(l_p)].
\tag{4}
$$

Indeed $W_m'=0$. Iterate (2) of the same angular argument using the difference there equal to $-(4p-1)u^2\lambda(K_p+L_p)/(2p(2p-1))$. The factors $B_{w_X}^-(l_p)$ retain the denominator at the top, including the last step.

## 3. Transfer estimates in the enlarged angular range

Use the limiting terminal vectors $R,C,E$ of [the radial integral](../../explicit/limitgap/README.md#1-the-radial-integral). For $R,C$ put $M_R,M_C$ respectively equal to one on a plain axis and $\sqrt{1+4/c^2}$ on a modified axis. Thus $M_R a\le8194$, $M_C b\le1026$, $M_R\sqrt b,M_C\sqrt b\le33$. For a vector $V=R,C$ of angle $c$ and $qN\ge2$ we have

$$
\begin{aligned}
|V_N|,|V|&\le M_V,\qquad |E_N^{\ast}|,|E|\le\eta=\min(1.01,1.42/\sqrt b),\\
|T_c^N(q)V_N-T_c(q)V|&\le M_V(1.1 c+1.5)\epsilon,\\
|T_b^N(q)E_N^{\ast}-T_b(q)E|&\le5.5\sqrt b\thinspace \epsilon .
\end{aligned}
\tag{5}
$$

The sine ratio satisfies $0\le c/(N\sin(c/N))-1\le.043\epsilon$ and $1-\cos(c/N)\le.126\epsilon$ since $8193^2\epsilon<.251$. To extend [transfer Lemma 1](../../explicit/limitgap/transfer.md#1-a-symmetric-step), keep the error (3) there for $\theta=c/N$. Its sum above index $k\ge2$ is at most $\theta/(6k)+.501\theta^2(1+L)$. Including the half rotations costs at most $1.1\theta$ in all. The regular estimate (2) there holds unchanged as $.501\theta(1+L)\sqrt{8193}<.030$ and $\sqrt\theta<.0056$. The recurrence and proof hold with even terminal degree. The continuum bounds of its Corollary 2 follow for these fixed angles in exactly the same way, by passing to limits in [the discrete estimates](../../explicit/transfer.md).

For the terminal comparison let $d_{\ast}=(1-w)c/2$. Then $p_{\ast}=(1+\epsilon)d_{\ast}\tan(c/N)/(c/N)+\delta\tan(c/N)/N$. Since the tangent ratio is between one and $1+.127\epsilon$, $(w,p_{\ast})$ differs from $(w,d_{\ast})$ by at most $1.14\epsilon$ times the latter length. Here $3\cdot8193\cdot2.24\epsilon<.001$. Inversion in the unit circle divides a distance by the product of the two lengths, proving the estimate on $V_N$ and the first transfer comparison. For $E_N^{\ast}$ write $n=(w_X,p_{\ast})/L_X$ on the column. Then $E_N^{\ast}$ is the rotation of $n$ by $\pi/2$ times its inner product with $(P_N(x),-uP_N'(x)/N)$. The same formula defines $E$ using $d_{\ast}$ and the regular solution $(J_0(b),-J_1(b))$. The unit vectors differ by at most $1.14\epsilon$, by expanding the squared distance and using $p_{\ast}\ge d_{\ast}$. Thus the initial discrepancy costs at most $(1.2\sqrt b+2.28\eta)\epsilon$. Add $1.1b\eta\epsilon$ for the transfer. This proves (5).
