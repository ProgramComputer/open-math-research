# The finite exchange determinant

Supporting result for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726), 26 December 2026. See the [agent-assisted review](review/README.md). No Lean or Rocq coverage. Uses the [localization notation](../interior/corner.md), [exchange identity](../interior/exchange.md) and [deformation](../../deformation.md). This is a necessary test for interior loss of positivity.

Let $m\ge2$, $M=C_m$, $0<\delta=z-M\le\lambda-M$, $\gamma=\delta(z-1)/z^2$ and $0<x,y<1$ with $q(x,y)=q(y,x)=0$. Write $s=x^2,t=y^2,u^2=1-s,v^2=1-t$. Define for $0\le i\le m$

$$
h_i=\frac{(4i+1)z}{z-B_i},\quad
g_i=\frac{2i(z-B_i)}{(4i+1)(z-C_i)},\quad
a_i=\frac{\gamma z h_{m-i}}{z-C_i},\quad
R_i=\gamma h_i h_{m-i}(g_i-g_{m-i}).
$$

Here $a_m=1$, $R_m=2m$ and $R_{m-i}=-R_i$. The factors $h_m,g_m$ have negative sign. Products in their definitions cancel the auxiliary denominator. Equivalently compute $R_m$ and $R_0$ separately. The exchange proof gives $|R_i|=O(1/\min(i,m-i))$ for the inner indices $1\le i<m$.

For $0\le i\le m$ set $D_{2i-2}=P_{2i-1}'$ if $i>0$ and zero otherwise. Use the univariate functions

$$
\begin{aligned}
W_i(X)&=P_{2i}(X)+D_{2i-2}(X)/(z-B_{i-1}),\\
c_i(X)&=P_{2i}'(X),\\
T_i(X)&=-(1-X^2)Z_{2i}'(X),\\
L_i(X)&=\frac{X T_i(X)-(z-C_i)(1-X^2) Z_{2i}(X)}{z-B_{i-1}},\\
\Omega_{il}(X)&=L_i(X)W_l(X)-W_i(X)L_l(X).
\end{aligned}
$$

In these formulas $B_{-1}=0$, and $T_i$ abbreviates the quantity indexed by $2i$ in the localization proof. The second Legendre solution $Z_n$ may include an arbitrary complex multiple of $P_n$ which can differ for $x$ and $y$. The multiplier is constant when differentiating. In particular $W_0=1$, $L_0=-X/z-(1-X^2)Z_0$.

**Proposition.** At an interior triple the following identity holds, with $j=m-i,r=m-l$ inside the sum.

$$
0=\sum_{0\le l<i\le m}\Omega_{il}(x)
\left[R_i a_r W_j(y) T_r(y)-R_l a_j c_j(y)L_r(y)\right].
\tag{1}
$$

All contributions in which both factors are drawn from the strictly lower product layers cancel. The pure index $i=m,l=0$ contributes $2m\Omega_{m0}(x)T_m(y)$. In particular, the only differences from a sum with one pure factor are terms carrying an inner $R_i$. The endpoint correction cancels exactly.

## Proof

Use squared variables $U=X^2,V=Y^2$. Identify even polynomials in $X$ with polynomials in $U$. Put $P(U,V)=Xq(X,Y)$ and $P^\ast(U,V)=P(V,U)$. By [the exchange proof](../interior/exchange.md),

$$
P=\gamma\sum_{i+j<m}h_i h_j W_i\otimes W_j
+\gamma\sum_{i+j=m}g_i h_i h_j W_i\otimes W_j,
\qquad
q(X,Y)=\sum_{i=1}^m a_i c_i(X) W_{m-i}(Y).
$$

In particular $P-P^\ast=\sum_{i=0}^m R_i W_i\otimes W_{m-i}$. Write $M_{ij}$ for the coefficients of $P$ on $W_i\otimes W_j$, including zeros. At a triple the functional $L_z$ kills

$$
\frac{P(U,V)P^\ast(s,V)-P^\ast(U,V)P(s,V)}{(U-s)(V-t)}.
$$

Indeed $P$ is a constant times $U A$, and $P^\ast$ the same constant times $B$, in the notation of [the deformation](../../deformation.md). Replacing $s$ in front of $A(s,V)$ by $U$ gives the squared-coordinate test times $U$ up to the normalization. The difference is a constant times $B(U,V)A(s,V)/(V-t)$, killed by $L_z$ by the kernel property.

For the product measure $\mu_z\otimes\mu_z$ multiply this test by $xyu^2v^2$. In the first variable use the linear functional

$$
\mathcal L_x(f)=xu^2\mu_z\left(\frac{f(U)-f(s)}{U-s}\right)+L_0(x) f(s),
$$

and similarly in the second. Subtraction of point evaluations has no effect. In the first variable their terms cancel because the numerator is zero at $U=s$. In the second variable each term contains $P(s,t)$ or $P^\ast(s,t)$. Direct substitution gives

$$
\mathcal L_x(W_i)=L_i(x),
\qquad
\mathcal L_y(W_jW_k)=L_{\max(j,k)}(y)W_{\min(j,k)}(y).
$$

For the first formula, the functional on $P_{2i}$ is $-u^2 Z_{2i}-x/z$. On $P_{2i-1}'$ it is $-u^2 Z_{2i-1}'+x(1-B_{i-1}/z)$ by [the divided-difference computation](../interior/corner.md#2-a-two-variable-determinant). Now $-u^2 Z_{2i-1}'=xT_i+2i u^2 Z_{2i}$ and $C_i=B_{i-1}+2i$. For the product, $W_j$ is $\mu_z$-orthogonal to all lower degrees, including when $j=m$. Multiply it by the divided difference of the lower or equal degree factor.

Thus the product contraction equals

$$
\sum_{i>l}\Omega_{il}(x)
\sum_{j,k}(M_{ij}M_{kl}-M_{lj}M_{ki})L_{\max(j,k)}(y)W_{\min(j,k)}(y).
$$

To compute the inner sum split

$$
M_{ij}M_{kl}-M_{lj}M_{ki}=(M_{ij}-M_{ji})M_{kl} + M_{ji}(M_{kl}-M_{lk})
+M_{ji}M_{lk}-M_{lj}M_{ki}.
$$

The final two terms cancel after swapping $j,k$. The first fixes $j=m-i$, the second $k=m-l$. In the second sum all remaining indices $0\le j\le m-i$ are smaller than $r=m-l$. Since $\sum_j M_{ji}W_j(y)=y a_{m-i} c_{m-i}(y)$, this part equals $-R_l y a_{m-i} c_{m-i}(y)L_r(y)$.

For the first sum we need $\mathcal L_y(W_j Y c_r)$ with $j<r$. The identity is

$$
\mathcal L_y(W_j Y c_r)= y[W_j(y)T_r(y)+W_j(1)(1-C_r/z)] .
$$

Indeed $Yc_r=(2r)P_{2r}+P_{2r-1}'$ is even. In the product divided difference the term containing $\Delta W_j$ against $Y c_r$ gives $(1-C_r/z)(W_j(1)-W_j(y))/v^2$ before the scaling by $yv^2$, since $P_{2r-1}'$ reproduces endpoint evaluation through degree $r-1$ for $I$. Also $\mathcal L_y(Yc_r)=y(T_r+1-C_r/z)$, by the two formulas above. Thus the product contraction consists of $y$ times the right side of (1) and an extra term

$$
y\gamma \sum_{i>l}\Omega_{il}(x)R_i h_l W_{m-i}(1).
$$

Finally $\sum_{l<i} h_l W_l=z P_{2i-1}'/(z-B_{i-1})$ reproduces endpoint evaluation through degree $i-1$ for $\mu_z$. This gives

$$
\sum_{l<i} h_l\Omega_{il}(x)=x(W_i(1)-W_i(x)).
$$

Indeed $\mathcal L_x(W_i\sum h_l W_l)$ is both $L_i\sum h_l W_l(x)$ by orthogonality and $W_i(x)\sum h_l L_l(x)+x(W_i(1)-W_i(x))$ by reproduction. The extra term is therefore

$$
-xy\gamma \sum_i R_i W_i(x)W_{m-i}(1)
=xy\gamma (q(1,x)-xq(x,1)),
$$

by antisymmetry and exchange. This is precisely the endpoint product subtracted in $L_z$ because $\kappa_z q(1,1)=\gamma$. Division by $y$ proves (1).

## A complex extension for a uniform test

At an interior triple assume $x\ge y$ by exchange. Set $U_i=T_i+1-C_i/z$ and $Z_n=Z_n^{\mathrm{real}}-i\pi P_n/2$, where the real function is the one in the localization argument. Write $L_i^0=\Re L_i$, $T_i^0=\Re T_i$, and use $\mathrm i$ for the imaginary unit where index ambiguity is possible. The following quantities extend to independent parameters $x,y\in(0,1)$. Unless stated otherwise single sums now range over $1\le i<m$ with $j=m-i$. Write $r=m-l$ in double sums.

$$
\begin{aligned}
A&=\frac1x\left[2mL_m^0(x)+\sum R_i L_i^0(x)W_j(y)\right]
+\mathrm i\frac\pi2 u^2 q(x,y),\\
B&= U_m(y)+\sum a_j \widetilde W_i(x,y)U_j(y),\\
E&=\frac{2m\delta}{2m+\delta}\frac{L_0^0(x)}x
\big[1-W_m(y)/W_m(1)\big]-\gamma[q(1,y)-yq(y,1)],\\
J&=\sum 2m a_j \frac{L_i^0(x)}x\big[c_j(y)L_m(y)-U_j(y) W_m(y)\big],\\
K&=\sum_{1\le i<l<m}R_i a_r \frac{\Omega_{il}(x)}x
\big[c_r(y)L_j(y)-U_r(y) W_j(y)\big].
\end{aligned}
$$

Both brackets in the last two sums are real by the cancellation of imaginary parts. For the modified $W_i$ use

$$
\begin{aligned}
\alpha_i&=\frac{2m+\delta}{z-B_{i-1}},\quad
H(y)=2m+\sum R_i\alpha_i W_j(y),\\
\widetilde W_i(x,y)&=W_i(x)-\alpha_i\frac{xq(x,y)-yq(y,x)}{H(y)} .
\end{aligned}
$$

Below we bound $H(y)$ away from zero for $m\ge4$. The point of this modification is to remove a large end term of $W_i(x)$ near $i=m$ without changing any value at the common zeros. Indeed with $V_i=W_i(x)-\alpha_i W_m(x)$ the same expression equals

$$
V_i+\alpha_i \frac{2m W_m(y)-\sum_{k=1}^{m-1}R_k V_k W_{m-k}(y)}{H(y)} .
$$

The top derivatives in $V_i$ cancel by $W_i=(Xc_i+(z-C_i)P_{2i})/(z-B_{i-1})$. The remaining derivative difference $c_i-c_m$ consists of just the $m-i$ top odd Legendre polynomials with their weights.

**Corollary.** The complex expression

$$
F=AB+E+J+K
\tag{2}
$$

is zero at every interior triple. In particular the uniform estimate

$$
\Re\frac{F}{T_m(x)T_m(y)}>0,
\qquad 0<y\le x<1,\quad 0<\delta\le\lambda-C_m
\tag{3}
$$

would exclude all interior triples at that degree. The denominators do not vanish by the Legendre Wronskian.

*Derivation.* Use the real second solution at $x$ and the complex one at $y$ in (1). Replace $T_r$ by $U_r$ in that identity. By the last summation formula in its proof the increase is

$$
\gamma x \sum_i R_i W_j(y)[W_i(1)-W_i(x)]
=\gamma x[q(1,y)-yq(y,1)]
$$

where the sum here runs from $0$ to $m$ and uses both common zeros. Thus subtract that endpoint term. For $l=0$ the contribution of $-W_i(x)L_0^0(x)$ from $\Omega_{i0}$ is

$$
-L_0^0(x)\left[2m W_m(y)U_m(y)-2m c_m(y)L_m(y)\right].
$$

Indeed $\sum_{i=1}^m R_i W_i(x)W_j(y)=2m W_m(y)$ by exchange, and $\sum_{i=1}^m a_jW_i(x)c_j(y)=-c_m(y)$ by $q(y,x)=0$. The Wronskian gives $W_m T_m-c_mL_m=-\delta/(2m+\delta)$. This proves the first term of $x E$.

The rest of $l=0$ gives $x A U_m(y)+2m\sum a_j L_i^0(x)c_j(y)L_m(y)$, since the imaginary summand in $A$ vanishes at a common zero. The $i=m,l>0$ terms give

$$
2m\sum a_r[L_m^0(x) W_l(x)-W_m(x)L_l^0(x)]U_r(y).
$$

In this last formula replace $2m W_m(x)$ by $2m W_m(y)-\sum R_i W_i(x) W_j(y)$. The single sums now give $xJ$ and the leading term of $x A(B-U_m(y))$. For the inner pairs with $i>l>0$, combine the two ordered contributions in (1) with the double sum from this replacement. The coefficient at $R_i a_r$ for each ordered pair then consists of $L_i^0(x)W_l(x)W_j(y)U_r(y)$ plus, only for $i<l$, the extra

$$
\Omega_{il}(x)[c_r(y)L_j(y)-W_j(y)U_r(y)].
$$

The first coefficient gives the remaining part of $x A(B-U_m(y))$ and the extra term gives $xK$. Divide by $x$ and use $\widetilde W_i=W_i$ at the two zeros. This proves (2).

**Status.** Equation (3) is an open sufficient estimate. The identity and equivalence of the altered expressions at zeros need independent review. Exploratory sampling in hmodel.py suggests room to prove (3) for $m\ge5$. The script tests only a finite set of points and does not certify a single full degree.

### Positivity of the denominator

For $m\ge4$, $1\le j<i$, $i+j=m$, note $|W_j(y)|\le W_j(1)$ by its expansion in ordinary Legendre polynomials with nonnegative weights. Thus

$$
|R_i|\le
\frac{4(M+3)(4i+1)(4j+1)}{(M-B_i)(M-B_j)}
\left[g_j(M)-g_i(M)\right],
\qquad
\alpha_i |W_j(y)|\le\frac{(2m+4) M}{(M-B_{i-1})(M-B_{j-1})}.
$$

Here $g_j(M)$ means the defining expression at $z=M$. Indeed $g_j-g_i>0$ by exchange, and decreases in $z$ by the formula $g_i=1/2-1/(2(4i+1))-2C_i/((4i+1)(z-C_i))$. Both upper bounds apply also to the exchanged indices. The first upper bound is at most $45/j$, since $M+3\le3m^2$, $(4i+1)/(2i-1)\le3$, $(4j+1)/(2j-1)\le5$, $(m+i+1)(m+j+1)\ge2m^2$ and $g_j(M)-g_i(M)\le1/(2j)$. The second is less than $1.7/j$ since $M\le2.25m^2$, $(M-B_{i-1})(M-B_{j-1})=(2i+1)(2j+1)(m+i)(m+j)\ge8ijm^2$ and $i>m/2$. Hence $|H(y)-2m|\le2\cdot45\cdot1.7\sum_{j\ge1}j^{-2}<300$ by bounding the sum by $1+1/4+\int_2^\infty t^{-2}\thinspace dt$. For $4\le m<150$ the sum of the paired original upper bounds is less than 7 by [denominator.py](denominator.py), using exact fractions. This proves $H(y)>0$ for every $m\ge4$.

### Reproduction so far

With Python 3.10 or later and assertions enabled, run

~~~sh
python3 -B exact.py
python3 -B denominator.py
~~~

The first checks the individual contractions and endpoint cancellation in the proof of (1), at three rational pairs for each $m=2,\ldots,10$. The second checks the finite part of the denominator bound. Both scripts need only the standard library.
