# Independent review of the finite exchange determinant

Agent-assisted open review, 26 December 2026, [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). **Pass for the [exchange identity](../../interior/exchange.md), [determinant (1), extension (2) and sufficiency of (3)](../exchange-determinant.md)** with the small-order denominator argument in Section 4 below. No Lean or Rocq verification.

I checked [Cui, Ding and Wu, Conjecture 3.2, v1, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20). The reduction concerns only total degree at $\theta=0$, $\lfloor k/2\rfloor=2m-1$, $m\ge2$. It uses the [kernel](../../../criterion.md#1-constructing-the-kernel), [deformation](../../../deformation.md) and [localization notation](../../interior/corner.md). The strict inequality (3) remains open. This review neither establishes it for any order nor addresses the axis separately.

## 1. The exact normalization

Use an **interior triple** to mean $C_m<z\le\lambda$, $0<s,t<1$ and all three equations $A_z(s,t)=B_z(s,t)=W_z(s,t)=0$ from the deformation. The two kernel zeros by themselves do not imply (1). In fact, write $S$ for the sum on the right of (1), and use $\ell_z$ from $Q_z=\ell_z X A_z(X^2,Y^2)$. At every simultaneous kernel zero with $x,y\in(0,1)$ the exact relation is

$$
F=\frac{S}{x}=u^2v^2(\gamma\ell_z)^2 W_z(s,t).
$$

This also shows precisely what would follow from (3). I give the details below. The additive multiple of $P_n$ in the second solution must be held fixed across degrees within each coordinate. The choices at $x$ and $y$ may differ.

## 2. Kernel and exchange

Instead of normalizing $W_m$ in an inner product, subtract the two consecutive even kernels in the original formula. Their difference at index $j<m$ is $h_j W_j$ since $B_j-B_{j-1}=4j+1$. Summation by parts in the formula for $Q_z$ gives $q=\sum_{i=1}^m a_i c_i W_{m-i}$ with the variables as in the draft. Now $Xc_i=2iP_{2i}+P_{2i-1}'$ yields directly

$$
\frac{z X c_i}{z-C_i}
=\frac{z P_{2i-1}'}{z-B_{i-1}}+\frac{2iz}{z-C_i}W_i
=\sum_{l<i}h_l W_l +g_i h_i W_i .
$$

Thus the full layer below $i+j=m$ is symmetric. On the top layer the difference has coefficients $R_i$, with $R_m=2m$, $R_0=-2m$ and $R_i=-b_{ij}$ when $i>j\ge1$. The auxiliary $h_m$ is finite and negative since $B_m-M=2m+1>4$. The endpoint $a_0$ always multiplies $c_0=0$ when it appears.

The displayed sign polynomial in the exchange proof agrees coefficientwise after clearing denominators. Its terms involving $\delta$ total less than $16+8(i^2+j^2)$, already beaten by $28i^2j^2+8ij(i^2+j^2)$. In the upper bound for $g_j-g_i$ the term $2C_i/((4i+1)(z-C_i))$ is at most $1/(2j)$ since $z-C_i\ge j(2m+2i+1)$. The bounds $150/j$, $3m/(2j)$ and $3$ for $b_{ij},|W_i|,|W_j|$ follow from the stated gaps. Each normalized pair costs $O(1/(mj^2))$, giving the asserted uniform error. This estimate does not bound a divided difference.

## 3. Determinant and complex extension

Put $P=Xq$, $P^\ast=P(V,U)$ as in the draft. At a simultaneous kernel zero their divided-difference determinant is $(\gamma\ell_z)^2$ times

$$
U\mathcal D_{A_z,B_z} + B_z(U,V)\frac{A_z(s,V)}{V-t}.
$$

The second term is killed by $L_z$ because the multiplier of $Q_z^\ast$ has degree at most $1+2(m-2)=2m-3$. The first contracts to the deformation polynomial. This checks the sign, the power of $\gamma\ell_z$ and the extra factor $U$.

The functional $\mathcal L_x$ on an even polynomial is the ordinary-coordinate functional of the localization proof. Averaging the linear divided difference over $\pm X$ inserts $x$ before the squared divided difference. Its values on $P_{2i}$ and $P_{2i-1}'$ give the stated $L_i$. For $W_jW_k$, put the divided difference on the smaller-degree factor against the larger one. This term vanishes by orthogonality, even when $j=k=m$, since the degree drops by one. For $j<r$, testing $Yc_r$ against a polynomial of squared degree below $r$ gives $(1-C_r/z)$ times its endpoint value. Consequently the two contractions needed are

$$
\mathcal L_y(W_j Yc_r)=y\big[W_j(y) T_r(y)+W_j(1)(1-C_r/z)\big],
\qquad
\sum_{l<i}h_l\Omega_{il}(x)=x\big[W_i(1)-W_i(x)\big].
$$

The second identity follows by testing the divided difference of $W_i$ against the kernel of degree $i-1$. Antisymmetrizing the first-coordinate factors leaves the coefficient $M_{ij}M_{kl}-M_{lj}M_{ki}$. Inserting $M-M^{\mathsf T}$ in the first slot fixes $j=m-i$ with $+R_i$. The second slot fixes $k=m-l$ with $-R_l$. The remaining two terms cancel under $j\leftrightarrow k$. Since $a_r(1-C_r/z)=\gamma h_l$, the product-measure contribution after scaling is

$$
y S + xy\gamma\big[q(1,x)-xq(x,1)\big].
$$

The endpoint numerator at $(U,V)=(1,1)$ is $q(1,1)[q(1,x)-x q(x,1)]$. Hence the last term cancels exactly by $\kappa_z q(1,1)=\gamma$. Dividing by $xy$ proves the formula for $S/x$.

For an independent check of the extension, the following identity keeps the residual terms even away from the zero set. Write $w=\mathrm i\pi/2$, $p=xq(x,y)-yq(y,x)$, $A_0=xA-wxu^2 q(x,y)$ and

$$
b=\sum_{i=1}^{m-1}a_j\alpha_i U_j(y),\qquad
d=L_0^0(x)U_m(y)+\sum_{i=1}^{m-1}a_j L_i^0(x) U_j(y)-\gamma x,\qquad j=m-i .
$$

Then, with $S$ using the real solution at $x$ and the shifted one at $y$,

$$
x H F-H S
=p(Hd-A_0 b)+2m H L_0^0(x)q(y,x)L_m(y)
+w x u^2 q(x,y) H B.
$$

To derive this, the substitution $T_r\mapsto U_r$ adds $\gamma x[q(1,y)-yq(y,1)-p]$. In the $l=0$ terms, the part involving $-L_0^0(x)$ is

$$
-L_0^0(x)\big[(p+2mW_m(y))U_m(y)
+2m(q(y,x)-c_m(y))L_m(y)\big].
$$

The Wronskian gives $W_mT_m-c_mL_m=-\delta/(2m+\delta)$, producing the positive first term of $xE$. In the $i=m,l>0$ terms substitute $2mW_m(x)=p+2mW_m(y)-\sum R_i W_i(x)W_j(y)$ with the sum restricted to inner indices. The double sum supplies $W_i(x)L_l^0(x)W_j(y)U_r(y)$ at each $R_i a_r$. For $i>l$, adding the original term replaces $W_i L_l^0$ by $L_i^0 W_l$. For $i<l$ the excess is exactly the bracket of $xK$ times $\Omega_{il}$ with positive sign. The diagonal needs no correction. This gives the displayed residual after inserting the adjustment $-p b/H$ in $B$ and the imaginary summand in $A$. Both residuals involving $q$ and the one involving $p$ vanish at simultaneous zeros. The imaginary shifts of $T_i$ and $L_i$ are $w(1-X^2)c_i$ and $w(1-X^2)W_i$, so the brackets in $J,K$ are real and $\Omega$ is unchanged.

## 4. Denominators and ordering

For $m\ge4$ I checked the two majorants in the draft. In the second, the factor $z/(z-B_{j-1})$ decreases, so one can bound it at $M$ independently of $2m+\delta$. The two paired constants are $45/j$ and less than $1.7/j$. The resulting tail bound is $153\cdot7/4<300$. The largest finite sum for $4\le m<150$ is $432671503/71424990<7$ at $m=5$.

For the corollary as written for all $m\ge2$, add the following two cases. At $m=2$ one has $R_1=0$ and $H=4$. At $m=3$ the same coarse bound from the draft gives $336/55>6$. Keep the exact $\delta$ in the product instead. Since $\alpha_1W_2(1)=\alpha_2W_1(1)$, direct substitution gives

$$
|H-6|\le 2 |R_2|\alpha_2 W_1(1)
=\frac{4\delta(21+\delta)(405-6\delta-\delta^2)}
{(11+\delta)(15+\delta)^2(18+\delta)}
\le\frac{4\cdot4\cdot25\cdot405}{11\cdot15^2\cdot18}<6.
$$

Thus $H>0$ throughout the required range. The Wronskian separately excludes $T_m=0$ for the complex solution because the real and imaginary parts would force the derivatives of both real solutions to vanish.

At a simultaneous zero, interchanging $x,y$ in the squared determinant for $P,P^\ast$ changes paths. The original determinant minus the exchanged one is

$$
P^\ast\thinspace \Delta_s\Delta_t P-P\thinspace \Delta_s\Delta_t P^\ast.
$$

Here each mixed divided difference has squared degree at most $m-2$. Both products are annihilated by $L_z$ by the same multiplier bound $2m-3$. Thus a triple also supplies a triple with $x\ge y$. The vanishing of $F$ there contradicts (3) if the latter is proved. This is a sufficient test only, and uses both the coordinate restriction and the full parameter interval.

## 5. Reproduction and scope of checks

Use Python 3.13.5 with assertions enabled and SymPy 1.14.0 for the last command. Run in this directory.

~~~sh
python3 -B ../../../infinity.py
python3 -B ../../interior/exchange-test.py
python3 -B ../exact.py
python3 -B ../denominator.py
python3 -B check_exchange.py
~~~

The scalar check passed for $1\le m<100$. The draft checks passed 36 exchange tests, 27 contraction tests and the finite denominator range. Their rational substitutions at $\delta=11/4$ lie above $\lambda-M$ for $2\le m\le8$ and below it for $9\le m\le13$. They exercise algebraic identities at arbitrary pairs, including endpoint substitutions with a formal second-solution seed. They do not test a simultaneous zero or the sign in (3).

The [independent script](check_exchange.py) passed the symbolic sign expansion, the parameter comparison, an independent sum over both orientations of the denominator majorants and seven polynomial tests for $2\le m\le8$. Each uses $z=M+1/2$ and checks $\kappa_z<1/z^2$. It solves the odd-even monomial Gram system, builds the squared deformation determinant directly by moments, evaluates the Legendre expressions by Rodrigues' formula and the integral correction, and checks the extension residual as a polynomial identity. The second-solution seeds and the formal shift are rational for the algebraic tests. Reduction modulo $(A_z(s,t), A_z(t,s))$ checks the normalized determinant formulas and interchange for the entire interior common-zero set at each tested parameter. These finite comparisons supplement the argument above.
