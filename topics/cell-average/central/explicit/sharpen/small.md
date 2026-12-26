# A lower radius bound and the beginning of the path

Use [the projection](../projection.md) with $0<t\le1$, $N=n+1\ge513$, $n=2m$ and $M=N(N+1)/2$. The aim is to use the sharper result over the whole continuation.

**Lemma 1.** At a common node $Q=G=0$ with $0<s,r<1$ and $r>1/2$, both $Nu,Nv$ exceed one.

**Proof.** Put $U=Nu$, $V=Nv$. If both are at most two, then $P_k$ through $k=N-1$ are positive in both coordinates. Indeed $|P_k'|\le k(k+1)/2$ from the Legendre expansion gives the lower bound

$$
1-\frac{2(1-1/N)}{1+\sqrt{1-4/N^2}}>0.
$$

Thus $D_{2i}$ in [the first expansion](../../even-axis/localize.md#2-two-expansions-of-the-kernel) are positive by their expansions in even Legendre polynomials. The coefficients and all $W_j(t)$ are positive, contradicting $Q=0$.

At a coordinate with radius at most one, $P_k\ge .74$ through $k=N$ by the same derivative argument. Consequently $D_n\ge .74 M$ there. At radius $Y>2$ the [derivative estimate (3)](mixed.md#1-transfer-and-derivative-estimates) gives $|D_n|/M\le1.82/Y^{3/2}<.644$. Also $|P_N|\le.8/\sqrt{Y}$ by [transfer (5)](../transfer.md). By [the scalar estimates (2)](README.md#1-scalar-estimates), which use only $\delta<6$ and $t\le1$, we have $0.976<X<1.026$ and $|M_f|<20$. The bound $\delta<6$ follows by monotonicity from $t=1$.

In $F=XD_n(s)+sP_N(s)M_f$, the ratio $F/M$ is therefore above $.72$ if $U\le1$ and has magnitude below $.662$ if $U>2$. For the other coordinate,

$$
\frac{g(r)}{rM}=t\frac{D_n(r)}M+\left(1-t+\frac{\delta}M\right)\frac{P_N(r)}r.
$$

This is at least $.74$ if $V\le1$. If $V>2$, then $|P_N(r)|/r<.63$ by the preceding bound for $r\ge.9$ and by $V>.43N$ otherwise. Hence $|g(r)/(rM)|<.65$. Comparing the sides of $F=g(r)/r$ proves the lemma. $\square$

**Proposition 2.** The [sharper localization](README.md) extends to $0<t<1/4$.

**Proof.** In both excluded ranges $Nv>1$ by Lemma 1 when $r>1/2$ and directly otherwise. Since $d\ge3N^2/8$, we have $L\ge3Nv/8>3/8$. This replaces the use of $1/t\le4$ in the [mixed estimates](mixed.md). The bound $r/L\le\sqrt{1+4/(Nv)^2}$ still holds by minimizing the same quadratic. All terminal estimates therefore hold unchanged. The scalar estimates there use $\delta<6$ and the formulas for the bend. In fact $\delta<6t<1.5$ by convexity of $z$ as a maximum of affine functions, since $z(0)=M$.

For $r>1/2$ use the leading-term proof of the sharper localization. Its lower bound (3) holds directly from $1/\delta>2/3$ and $X>0$. The bound for small $Nv$ that uses $1/t\le4$ is replaced by $1/L<8/3$. For the other ranges use the same $r/L$ estimate as before. Thus $B_0/\delta>.30$, which contradicts the mixed estimates for $R\ge512$.

If $r\le1/2$ and $R=Nv\ge8192$, use the second order. The lower bound (1) of [the horizontal argument](horizontal.md) uses only the scalar estimates (2), $\delta<5.62$, the upper bound on $r/L$ and the transfer bounds. The subtracted term is at most $1.0001\rho/v^{3/2}$ since $|q|\le s/u$. This is less than $.001$ by $v\ge\sqrt3/2$ and $\rho d\le1.5(1+2/N^2)$. Hence $B_0>.99$, while the mixed cost is below $.073\delta<.11$. This gives the other exclusion. $\square$
