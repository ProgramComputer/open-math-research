# Telescoping the two mixed sums

This is the estimate used in the [sharper even localization](README.md). Assume the [projection and order convention](../projection.md) with $R\ge512$. In particular $R=Nw$, $S=Nb_0$, $w$ is the row sine, $b_0$ is the column sine, $N=2m+1$ and $1/4\le t\le1$. The proof works at the common nodes where the formulas for the terminal states apply.

**Lemma 1.** The following table gives strict upper bounds on $(|S_1|+|S_2|)/\delta$. A bound in a separate column is on $|S_i|/\delta$.

| Lower bound on $R$ | Range of $S$ | Combined | First | Second |
|---|---|---|---|---|
| 512 | $0<S\le16$ | .273 | | |
| 512 | $16\le S\le128$ | .170 | | |
| 512 | $128\le S\le R$ | .300 | | |
| 8192 | $0<S\le .501R$ | .041 | | |
| 8192 | $0<S\le 1.001R$ | .065 | .032 | .034 |
| 8192 | $0<S\le 1.16R$ | .073 | | |

In the second order with $S\ge1$ the **first** estimate in the row with separate columns improves to

$$
|S_1|/\delta < .032\thinspace (r/L)\thinspace |P|,\qquad
P=\sqrt{\pi S/2}\thinspace P_N(s),
\tag{1}
$$

with a non-strict inequality when $P=0$. This refinement matters near the horizontal axis. Large losses in the leading terms there force $P$ to be small.

The main trick is to telescope the row derivative *before* estimating the partial sums. Its coefficient grows almost linearly, offsetting the decay of the mixed coefficient. For the other coordinate, an exact difference formula controls what remains of the large column.

## 1. Transfer and derivative estimates

Use $U_l=(h_l,q_l)=(w^2p_l',lw p_l)$ as in the [transfer argument](../transfer.md) for a linear combination of $P_l,Z_l^{\mathrm{real}}$. Write

$$
\tau(Y)=\begin{cases}2.5&Y<1,\\
\sqrt{(2Y+1)/(2Y-1)}&Y\ge1.
\end{cases}
$$

For $1\le k\le N$ and $|U_N|\le1$ we have

$$
|U_k|\le \min(1,\sqrt{k/N}+1.83/\sqrt R),\qquad
|p_k|\le \frac{\tau(R)}{w\sqrt{kN}}.
\tag{2}
$$

For the first bound, when $kw\ge1$, the transfer estimate (2) there gives $|U_k|^2\le (k+2/w)/N$. For $kw<1$ and $R<1$ contract directly from $N$. For $kw<1$ and $R\ge1$ contract from $K=\min(N,\lceil 1/w\rceil)$. In this range $|U_k|\le1.83/\sqrt R$ since $y(2y+1)/(2y-1)\le10/3$ on $1\le y\le2$. Here and below the same conclusions hold with $w,R$ replaced by $b_0,S$, allowing arbitrarily small $S$.

To prove the second bound, for $R<1$ use (3) of the transfer argument. For $R\ge1$, take the matrix whose columns are $U_l$ for $P_l,(2/\pi) Z_l^{\mathrm{real}}$. Its absolute determinant is $2lw/\pi$ by the Wronskian. Its norm at $N$ is at most $\sqrt{2R/\pi}\thinspace \tau(R)$. Indeed the proof of transfer (4) works for every unit linear combination of the two columns. The energy bound at odd degrees is given there for every unit projection. It gives the same limiting upper bound on $kw|(p_k,wp_k'/k)|^2$ by writing $p_k=Y/\sqrt w$ and differentiating at fixed $w>0$. Transfer back to $N$. Dividing the matrix norm by the absolute determinant now bounds the norm of the inverse. The row of values at degree $k$ has length at most $\sqrt{2/(\pi kw)}$ by transfer (5) for odd degrees and the [even energy estimate](../../axis/finite/tail.md#1-coefficients-and-wave-bounds) for even degrees. Multiplication proves (2).

For $k=2i+1\ge3$, the same energy estimate for $P_k$ gives

$$
|D_{2i}|\le\min\left(C_i,.91\sqrt{2i+2}/w^{3/2}\right).
\tag{3}
$$

In detail, the energy $Y^2+(Y')^2/((k+1/2)^2+1/(4w^2))$ for $Y=\sqrt{\sin\theta}\thinspace P_k(\cos\theta)$, $w=\sin\theta$, is bounded by $2/(\pi k)$. Thus $w^{3/2}|P_k'|/\sqrt{k+1}$ is bounded by $\sqrt{(2/\pi)(1+1/(2k(k+1)w^2))}$ by Cauchy–Schwarz. This suffices for $kw\ge1.35$. Otherwise use $|P_k'|\le k(k+1)/2$ by its Legendre expansion, giving a normalized bound of $(1.35)^{3/2}\sqrt{4/3}/2<.91$.

## 2. Column estimates

The [scalar bounds](README.md#1-scalar-estimates) imply $|b_1|\le1.026$ in the projected sums. The terminal norms of $\mathcal A,\mathcal C$ are at most $1.001,B$, respectively, with

$$
B=\min(4,\sqrt{1+4/S^2}),\qquad
\eta=1.03\min(1,.8\tau(S)/\sqrt S).
$$

Indeed $r/L\le\min(4,\sqrt{1+4/(Nv)^2})$ by minimizing $t^2+(1-t)^2(Nv)^2/4$. The norm of the terminal state for $\mathcal B$ is at most $\eta N/b_0$ by the table in the projection argument. In the first order use $|\beta|L\le\min(1,.8\tau(S)/\sqrt S)$ by transfer (4). In the second use $|P_N(s)|\le\min(1,.8/\sqrt S)$ and $\sqrt{X^2+(suM_f/N)^2}\le1.03$. Here $|M_f|\le20$.

Put $Y_j=\mathcal B(W_j)/\eta$. We have $|Y_m|\le2 b_0$. Indeed in the first order the exact endpoint formula in projection Lemma 3 gives the bound using $v(t+d/N)/L\le1/r\le2$ by Cauchy–Schwarz. In the second order that formula gives $|Y_m|\le2.27s u^2\le1.135u$. The [column recurrence](../mixed.md#1-coefficients-and-initial-estimates) gives, for $2\le j\le m$,

$$
Y_{j-1}=\frac{T_j(\alpha)}{T_{j-1}(\alpha)}Y_j+E_j,\qquad
|E_j|\le (1+1/(4j-2))\frac{S}{j}V_j ,
\tag{4}
$$

where $V_j$ is the norm at $2j-1$ of the underlying column solution scaled to have terminal norm at most one, using the factor $b_0/(N\eta)$. The difference is the scaled operation on $P_{2j-2}-P_{2j}$. By (2) and contraction,

$$
V_j\le\min\left(1,\sqrt{2j/N}+1.83/\sqrt S,
\sqrt{2j/N}(1+1/(2j b_0))\right).
$$

For the last alternative, if $(2j-1)b_0<1$ use $1.83\le \sqrt{2j b_0}+1/\sqrt{2j b_0}$. Otherwise transfer (2) bounds the squared factor by $1+2/(4j b_0-b_0-1)\le1+1/(j b_0)$.

For $1\le i<m$, $j=m-i$ we obtain

$$
\begin{aligned}
|Y_j|&\le S(2/N+1.17\log(m/j)),\\
|Y_j|&\le\sqrt{m/j}\min(Z,2.17i S/m),\qquad
Z=\begin{cases}3&S<8,\\
2.5&S\ge8.\end{cases}
\end{aligned}
\tag{5}
$$

For $i>m/2$ one can replace $Z$ by $Z_1$, where $Z_1=Z$ for $S<1$ and otherwise

$$
Z_1=\min(Z,1.002\tau(S)+2.84/S).
$$

The first inequality of (5) follows by summing (4) from $m$. Also $\log(m/j)\le i/\sqrt{mj}$ gives the bound with $2.17$. The other bound follows from (2) and $T_j(\alpha)\ge i(N+2j+2)$, which give

$$
|Y_j|\le\tau(S)\sqrt{N/(2j)}+\frac{N}{(N+2j+2)i b_0}.
$$

For $i>m/2$ this proves the $Z_1$ alternative using $N/m\le2.004$. For $S<2$ the logarithmic bound suffices since $\sqrt x\log(1/x)\le2/\mathrm e$. For $2\le S<8$ use the direct bound for $i b_0\ge.6$ and the $2.17$ bound otherwise. For $S\ge8$, $i>m/2$ is covered by the direct estimate. For $i\le m/2$ split at $i b_0=.5$, using $N/(N+2j+2)\le2/3$.

For the second order with $S\ge1$, each explicit upper bound on $V_j$ may include the extra factor $|P|$ from (1). Indeed $|P_N(s)|\le.8|P|/\sqrt S$ and $\eta\ge1.03\cdot.8/\sqrt S$. Thus the terminal state used in these bounds is smaller by this factor. The estimates for $Y_j$ include it as well, starting at $m$. When bounding $E_j$ in (4) insert the refined bound for $V_j$ only once.

## 3. Exact row difference and summation

Write $\omega_j=1+1/(4j)$. Directly from the [mixed coefficients](../projection.md#2-choosing-the-order),

$$
a_i\le1.003\delta\omega_j/(i+1).
$$

Indeed $T_i(\alpha')\ge j(N+2i+2)$, $T_{j-1}(\alpha)\ge(i+1)(N+2j)$ and $(N+2i+2)(N+2j)\ge2N^2$. Define

$$
l_i=\frac{(2i+1)(2i+2)}{4i+3},\qquad c_i=a_i l_i/\delta.
$$

The derivative identity gives $\mathcal A(D_{2i})=l_i(p_{2i}-p_{2i+2})$ for the underlying row solution. Thus $c_i\le1.003\omega_j$. For $j\ge2$,

$$
\left|c_{i+1}\frac{T_j(\alpha)}{T_{j-1}(\alpha)}-c_i\right|
\le c_i(1/j+1/i).
\tag{6}
$$

After dividing by $c_i$ the relevant ratio is a product. The first factor $(4j-3)T_i(\alpha')/((4j+1)T_{i+1}(\alpha'))$ is between $1-1/j$ and $1+1/((4j+1)(j-1))$. The second is $(l_{i+1}/l_i)T_j(\alpha)/T_{j-2}(\alpha)$. This lies between $1-1/i$ and $1+1/i$ since $1+1/(i+1)\le l_{i+1}/l_i\le1+1/i$ and $T_j/T_{j-2}\ge i/(i+2)$. The $T$ ratios are worst at parameter one and $z=C_m$. Multiplication proves (6).

Let $K=\lceil1/(2w)\rceil$ in this section only, $l=m-K$, $J=\log R$, $M=2\sqrt R+\pi$ and $f=\sqrt{2.17 Z S}$. We claim

$$
\begin{aligned}
|S_1|/\delta&\le\frac{1.01\eta}R (D_1+D_2+H+C+E),\\
D_1&=1.125\min\lbrace ZM,Z_1M+4Z,S(.585J^2+1.84+2(J+2)/R)\rbrace ,\\
D_2&=1.125(4f+Z\pi),\\
H&=1.26\min\lbrace 3Z_1\sqrt R,S(1.17(2J+1)+4/R)\rbrace ,\qquad C=1.01 f,\\
E&=\pi S+\min\lbrace 1.83\sqrt S(J+3.04),1.51M\rbrace .
\end{aligned}
\tag{7}
$$

To see the terms in this estimate, telescope the sum through $i=l$. After removing $\delta\eta$ its value is

$$
c_1p_2Y_{m-1}-c_l p_{2l+2}Y_K+
\sum_{i<l}p_{2i+2}
\left[\left(c_{i+1}\frac{T_j}{T_{j-1}}-c_i\right)Y_j+c_{i+1}E_j\right].
$$

The row bound (2) gives $|p_{2i}|\le1.005\sqrt{m/i}/R$, since $N/(2m)\le1.002$ and $\tau(R)<1.002$. The factors $1.005$ and $1.003$ have product below $1.01$. The first term costs at most $C$ inside (7) by (5), $\sqrt m\min(Z,2.17 S/m)\le f$, and $\omega_{m-1}\sqrt{m/(m-1)}<1.01$.

The other boundary term, combined with the omitted tail $j<K$, costs at most $H$. For the boundary use $\sqrt{m/(l+1)}\le1.002$ and $m/K\le R$. In the tail $m/(i+1)\le1.002$ and $|\mathcal A(D_{2i})|\le1.001$. Sum (5) by integrating from zero to $N/(2R)$, since $K-1<N/(2R)$. The two tail bounds before the common $1.26$ are at most $\sqrt{N/(2m)}\thinspace 2 Z_1\sqrt R$ and $(N/(2m)) S(1.17(J+1)+2/R)$. The extra $N/(2m)\le1.002$ fits in $1.26$ because $1.25\cdot1.002^2<1.26$.

For clarity, the elementary sum bounds used below are

$$
\begin{aligned}
&\sum_{i=1}^{m-1}\frac{1+1/j}{\sqrt{ij}}\le\pi,\qquad
\sum_{j>K}\frac{m}{j\sqrt{ij}}\le M,\\
&\sum_{j>K}\frac{\sqrt{m/i}}j\le J+2,\qquad
\sum_{j>K}\frac{\sqrt{m/i}}{j^2}\le1+(J+2)/m.
\end{aligned}
\tag{8}
$$

Here $i=m-j\ge1$. For the first sum integrate $1/\sqrt{x(m-x)}$ on centered unit intervals by convexity. The missing ends save $2\sqrt{2/m}$. The extra $1/j$ costs at most $(2.625+\pi/\sqrt m)/\sqrt m$, using $\sqrt{m/i}\le1+j/\sqrt{mi}$ and $\sum j^{-3/2}<2.625$ by summing through 16 and integrating the rest. This suffices since $m\ge256$. The other bounds follow from the same square-root inequality and $\sum_{j>K}j^{-3/2}\le2/\sqrt K$, $\sum_{j>K}1/j\le\log(m/K)$.

In (6) the $1/j$ part costs $D_1$. Use $\omega_j\le1.125$ and (8), applying (5) first with $Z$, then with $Z_1$ for $i>m/2$ and $Z$ elsewhere. The latter costs at most $4Z$ for $i\le m/2$ by summing $1/\sqrt i$. Alternatively, for the logarithmic estimate,

$$
\sum_{j>K}\frac{\sqrt{m/i}}j\log(m/j)\le
\frac12\log^2(m/K)+\frac1m\sum_{i=1}^{m-1}\sqrt{i/j}
\le J^2/2+\pi/2 .
$$

Use the same square-root inequality, $\log(m/j)\le i/\sqrt{mj}$ and symmetry. The $1/i$ part costs $D_2$ by (5) and

$$
\sum_i\frac{m}{i\sqrt{ij}}\min(Z,2.17 i S/m)
\le \int_0^\infty\frac{\sqrt m}{x^{3/2}}\min(Z,2.17xS/m)\thinspace dx+Z\pi=4f+Z\pi.
$$

For the differences (4), $\omega_{j-1}(1+1/(4j-2))\le1+1/j$. Insert the two alternatives for $V_j$. The $\sqrt{2j/N}$ contribution costs at most $\pi S$ by (8). The $1.83/\sqrt S$ error costs at most $1.83\sqrt S(J+3.04)$ since $(J+2)/m\le.04$. The other error costs at most $(.75N/m)M\le1.51M$ by $j\ge2$. This proves (7). For (1) retain the factors $|P|$ and $r/L$ from the column and row estimates.

## 4. The ordinary derivative and arithmetic

By (2) and contraction,

$$
|\mathcal C(W_j)|\le B\left(\frac{b_0\tau(S)}{\sqrt{2jN}}+\frac1{Ni}\right).
$$

Use (3), the mixed coefficient bound and (8). This gives

$$
|S_2|/\delta\le \frac{1.04 B}R\left(.91\pi S\tau(S)/\sqrt R+6.5\right).
\tag{9}
$$

Indeed the second term uses $|D_{2i}|/(i(i+1))\le\min(3,1.29/(iw)^{3/2})$. Multiply the integral of that decreasing function by $1.25 w$ to get $1.25\cdot3\cdot3^{1/3}\cdot1.29^{2/3}<6.5$.

The [rational checks](check.py) evaluate (7) and (9). For fixed $S$ the bounds decrease as $R$ increases from either lower endpoint $R_0$. For $S\ge aR_0$ when the table uses $S\le aR$, put $R=S/a$ and use the square-root alternatives for $D_1,H,E$. They are the minima at $S=aR_0$ in these rows and all resulting costs decrease with $S$. The script covers the remaining interval at $R=R_0$, extending its right endpoint up to the next integer. For each lower endpoint $L$ use step $2^{\lfloor\log_2(\max(1,L))\rfloor}/256$ with the last step trimmed. Evaluate $B,\tau,\eta,Z,Z_1$ at the left endpoint and positive powers of $S$ at the right endpoint. All square roots are enclosed from above on the mesh $10^{-10}$ and $\pi$ is replaced by $3.142$. This gives the bounds stated in Lemma 1.
