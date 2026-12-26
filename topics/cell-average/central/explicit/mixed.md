# Bounding both mixed sums

Use [the projection notation and order convention](projection.md). Assume $R\ge 2^{24}$. We will prove $|S_1|+|S_2|<.22$ uniformly for $0<S\le1.16R$. The calculation uses absolute values when both radii are large and comparable. When $S$ is smaller we need cancellation of the row terms.

## 1. Coefficients and initial estimates

With $1\le i\le m-1$, $j=m-i$, the coefficients satisfy

$$
a_i\le7.51/i,\qquad
\left|1-\frac{a_{i+1}}{a_i}\frac{T_j(\alpha)}{T_{j-1}(\alpha)}\right|\le\frac1j+\frac2i\quad(j\ge2).
\tag{1}
$$

Indeed $T_i(\alpha')\ge j(N+2i+2)$ and $T_{j-1}(\alpha)\ge(i+1)(N+2j)$. The product of the two parentheses involving $N$ is at least $2N^2$ since $(N+2i+2)+(N+2j)=3N+1$. Use $\delta<6$ and $z<.500001N^2$. For the second bound, the change in $(4j+1)/T_i(\alpha')$ has ratio between $1-1/j$ and $(4j-3)j/((4j+1)(j-1))\le1+1/j$. This uses that $T_i/T_{i+1}$ increases in the coefficient of $C_i$, and is bounded by $j/(j-1)$ at coefficient one. The other two ratios are $T_j/T_{j-1}$ and $T_{j-1}/T_{j-2}$, between $i/(i+1)$ and one by the same argument.

Normalize the column values as $Y_j=\mathcal B(W_j)/\eta$. We always use $\eta=\min(1.001,1.41/\sqrt S)$, reduced further to $.81/\sqrt S$ for $S\ge100$. The normalized state of the underlying solution has norm at most $N/b_0$. Thus (3) of [the transfer estimate](transfer.md) at $2j$ shows

$$
|Y_j|\le 2.5\sqrt{N/(2j)}+1/(i b_0).
$$

We also have the damping identity

$$
Y_{j-1}=\frac{T_j(\alpha)}{T_{j-1}(\alpha)}Y_j+E_j,\qquad
|E_j|\le \frac{4j-1}{2j(2j-1)} S \le1.17 S/j\quad(j\ge2).
\tag{2}
$$

Indeed the difference equals the normalized operation applied to $P_{2j-2}-P_{2j}$ by the derivative recurrence. This is $(4j-1)h_{2j-1}/(2j(2j-1))$ times $b_0^2$ for the normalized solution. Use contraction.

**Lemma 1.** The following bounds hold simultaneously:

$$
|Y_j|\le 5\sqrt{N/(2j)},\qquad
|Y_j|\le S(3/N+1.17\log(m/j)),\qquad
|Y_j|\le 7.1 i S/N\quad(i\le m/2).
\tag{3}
$$

**Proof.** Starting with $|Y_m|\le 3b_0$ by the projection lemma gives the second bound by (2). For $j\ge m/2$ the exact coefficient in (2) is at most $4.1/N$, proving the third bound. To see the first, use the direct estimate when $i b_0\ge.7$. Otherwise for $i\le m/2$ the third estimate suffices. For $i>m/2$ use the second one with $S<2.81$ and $\sqrt{x}\log(1/x)\le2/\mathrm e$ on $(0,1]$. $\square$

## 2. The sum with the ordinary derivative

**Lemma 2.** We have $|S_2|\le .038$.

**Proof.** Put $B=\min(4,\sqrt{1+4/S^2})$. The terminal norm of $\mathcal C$ is at most $B$ by the same calculation as for $\mathcal A$ in [the projection argument](projection.md). By (3) of the transfer estimate and contraction,

$$
|\mathcal C(W_j)|\le B\left(2.5 b_0/\sqrt{2jN}+1/(Ni)\right).
$$

By (4) of that estimate we have

$$
|D_{2i}|\le\min(6i^2,2.43\sqrt i/w^{3/2}).
$$

Indeed for $(2i+1)w\le1$ use $|D_{2i}|\le C_i\le(2i+1)^2$ from its Legendre expansion and otherwise use $1.4\sqrt{2i+1}\le2.43\sqrt i$. We use

$$
\sum_{i=1}^{m-1}\frac1{\sqrt{ij}}\le\pi,\qquad
\sum_{i\ge1}\min(6,2.43/(iw)^{3/2})\le11/w.
$$

The first follows by integrating the convex summand on unit intervals centered at the indices. The second follows by integrating from zero. Consequently

$$
|S_2|\le 7.52\left(
\frac{2.43\cdot2.5\pi}{\sqrt 2}\frac{1.16R+2}{R^{3/2}}
+\frac{44}R
\right)<.038,
$$

where $BS\le S+2$. $\square$

## 3. Large column radius

**Lemma 3.** For $S\ge R/8$, $|S_1|<.15$.

**Proof.** By (3) of the transfer argument and the norm of $\mathcal A$,

$$
|\mathcal A(D_{2i})|\le1.001(3\sqrt{i/N}+\sqrt{6/R}).
$$

Use (1) and the first bound in (3) for the first summand. For the second we have

$$
\sum_{i=1}^{m-1}|Y_j|/i\le 7.1(2+\log S)+21.
$$

In fact up to $N/S$ use the last bound in (3), and up to $m/2$ thereafter use $5\sqrt{N/(2j)}\le7.1$ and the harmonic sum. For $i>m/2$ use $1/i\le2/m$ and $\sum_{j\le m/2}1/\sqrt j\le2\sqrt{m/2}$. Altogether

$$
|S_1|\le\frac{7.52\cdot.81}{\sqrt S}
\left(\frac{15\pi}{\sqrt2}+\sqrt{6/R}\big(7.1(2+\log S)+21\big)\right)<.15 .
$$

The right side decreases in both parameters in this range. $\square$

## 4. A smaller column radius

**Lemma 4.** If $S<R/8$ then $|S_1|<.18$.

**Proof.** Set $k=\lceil N/R\rceil$ and $l=m-k$ so $l>.499N$. Retain $1\le i\le l$ in the summation by parts. The remaining tail has $j<k$, hence $a_i\le16/N$ and $|\mathcal A(D_{2i})|\le1.001$. Define

$$
D=\sqrt N\sum_{i<l}\frac{|Y_j|}{j\sqrt i},\qquad
E=2\sqrt N\sum_{i<l}\frac{|Y_j|}{i^{3/2}},\qquad
L_0=2.01\log R+4.1 .
$$

All sums start at one. In particular $\sqrt N\sum_{i<l}1/(j\sqrt i)\le L_0$: for $i\le m/2$ sum $1/\sqrt i$ with $1/j\le2/m$, and for $i>m/2$ use $\sqrt{N/i}\le2.01$ with $\sum_{k<j\le m}1/j\le\log R$.

[The partial sum estimate](transfer.md) gives a bound $6.01\sqrt{iN}/R$ on the row sum through $i$. In the difference of $a_iY_j$ and $a_{i+1}Y_{j-1}$ use (2) followed by (1). Thus

$$
\frac{|S_1|}{\eta}\le\frac{17}{N}\sum_{j<k}|Y_j|
+\frac{48}R\left(\sqrt{N/l}|Y_k|+D+E+1.17 S L_0\right).
\tag{4}
$$

In $E$, for $i\le m/2$ use $|Y_j|\le7.1\min(1,iS/N)$ and integrate the resulting decreasing summand from zero. For $i>m/2$ bound $2\sqrt N/i^{3/2}\le16.1/N$ and sum $5\sqrt{N/(2j)}$. This gives $E\le56.8\sqrt S+57$.

For $S\ge100$, (3) bounds the tail term by $121/\sqrt R$ and the endpoint term by $241/\sqrt R$. To bound $D$, on $i\le m/2$ use $|Y_j|\le7.1$ as above. On $i>m/2$ the contribution is at most

$$
2.01\cdot5\sqrt{N/2}\sum_{j>k}j^{-3/2}\le14.22\sqrt R .
$$

Together $D\le30+14.22\sqrt R$. With $\eta\le.081$ and $\eta\sqrt S\le.81$ the bound in (4) gives

$$
|S_1|\le
.081\left(\frac{362}{\sqrt R}+\frac{48(87+14.22\sqrt R)}R\right)
+\frac{48\cdot.81\cdot56.8}{R}
+\frac{48\cdot.81\cdot1.17 L_0}{\sqrt{8R}}<.18.
$$

For $S<100$ use the logarithmic bound in (3). It gives $D\le1.18 S\log R\cdot L_0$ and $|Y_k|\le1.18 S\log R$. The tail sum in (4) is at most $1.18 S(1+\log R)N/R$ before multiplying by $17/N$, by integration from $0$ to $N/R$. Use $\eta S\le14.1$, $\eta\sqrt S\le1.41$ to obtain

$$
|S_1|\le\frac{14.1}R
\left(17\cdot1.18(1+\log R)+80\cdot1.18\log R+
48 L_0(1.18\log R+1.17)\right)
+\frac{48}R(56.8\cdot1.41+57\cdot1.001)<.034.
$$

Both displayed upper bounds decrease for $R\ge2^{24}$. This proves the lemma. $\square$

Combining the three estimates gives the claimed $.22$ bound.
