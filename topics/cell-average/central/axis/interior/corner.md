# Localization at the corners of the cell

Reviewed partial theorem for [Cui, Ding and Wu, Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20), [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). 26 December 2026. See the [independent review](corner-review.md). No Lean or Rocq proof. The argument does not need the finite computations in the axis proof.

**Proposition.** Use the notation of [the deformation](../../deformation.md). There are absolute constants $0<c<C<\infty$ such that, for every $m\ge2$ and $C_m<z\le\lambda$, any simultaneous real zero of $A_z(s,t), B_z(s,t), W_z(s,t)$ in $[0,1)^2$ satisfies

$$
c\le m\sqrt{1-s},\thinspace m\sqrt{1-t}\le C.
$$

Thus a sequence of obstructions can persist to unbounded degree only on the scale $m^{-2}$ from a corner in **both** squared coordinates. The constants are existential. The [limiting equations](limit/limit.md) and their [exclusion](bessel/exclusion.md) address precisely this scale.

The proof uses two Legendre solutions. A determinant of divided differences has a large diagonal term involving derivatives of the second solution. At a zero, the first solution cannot have a large derivative, so the Wronskian forces the diagonal term away from zero. Two complications are a large group of end coefficients and the possibility that only one coordinate is at the endpoint scale. We separate one endpoint polynomial as an extra basis element. Its divided difference has an exact cancellation. For the second complication we sum a slowly varying array against a rotating pair of solutions.

## 1. Notation and a change of basis

Put $x=\sqrt{s},y=\sqrt{t}$ and write

$$
u=\sqrt{1-x^2},\quad v=\sqrt{1-y^2},\quad a=mu,\quad b=mv,
\qquad M=C_m=m(2m+1),\quad N=B_{m-1}=m(2m-1).
$$

Below $u,v$ are angular sines. They differ from the polynomial variables of the deformation. Retain $C_i=i(2i+1), B_j=(j+1)(2j+1)$ and write $\delta=z-M$. By [the scalar bound](../../criterion.md#2-two-scalar-bounds), $0<\delta<4$. Put $\gamma=\delta(z-1)/z^2$ and $q=\gamma Q_z$ where $Q_z$ is the original kernel. Denote by $P_n$ the Legendre polynomial with value 1 at 1. Use

$$
c_i=P_{2i}',\qquad e_j=P_{2j}\ (0\le j<m),\qquad e_m=P_{2m-1}'/(2m).
$$

The extra element is a linear combination of the others. It records a contribution near the end of the Legendre sum whose uncombined coefficients would be too large. Expand

$$
q(X,Y)=\sum_{i=1}^m\sum_{l=0}^m A_{il} c_i(X)e_l(Y),\qquad A_{m0}=1.
$$

The other entries of row $m$ vanish. For $i<m$, let $j=m-i$, $w_l=4l+1$ and

$$
\alpha_i=\frac{\delta(z-1)w_j}{(z-C_i)(z-B_{j-1})}.
$$

The row has the form

$$
\sum_l A_{il}e_l
=\alpha_i\left(e_j-\frac{\sum_{j<l<m} w_l e_l}{z-B_j}\right)+\beta_i e_m,
\qquad \beta_i=\frac{2m\alpha_i}{z-B_j}.
$$

This follows by grouping $P_{2i}'$ in the kernel formula and using $\sum_{l<m}w_l e_l=2m e_m$. Put $\beta_m=0$. Uniformly in $z$,

$$
\alpha_i=O(1/i),\qquad \sum_{l<m}|A_{il}|\le2\alpha_i,\qquad \beta_i=O(1/i^2).
\tag{1}
$$

Indeed $z-C_i\ge2jm$, $z-B_j\ge im$ and $\sum_{j<l<m} w_l=N-B_j<z-B_j$. The ordinary coefficients in each row are supported on $l\ge m-i$.

At any triple in the proposition $q(x,y)=q(y,x)=0$. Both $a,b$ have a positive absolute lower bound already at common zeros. To see this, recall the normalized last summand in [the exterior estimate](../../deformation.md#3-the-first-singularity). Its proportion is bounded strictly above $1/5$ by an absolute margin. Indeed the bounds there and in the criterion are strict at each finite order and have a lower limit at least $1/4$ as $m\to\infty$. At $X=1$ every other normalized summand is at least $-1/4$ times its value at $(1,1)$, so $q(1,Y)\ge c_0 q(1,1)$ on the cell with $c_0>0$. The Legendre coefficients of $q$ in the ordinary product basis are nonnegative by the kernel formula. Thus $|\partial_X q|\le M q(1,1)$ there by $|P_r|\le1$ and $|P_r'|\le r(r+1)/2$. A zero requires $1-x\ge c_0/M$, and similarly for $y$.

## 2. A two-variable determinant

Let $\mu=I-E/z$ as in the criterion. Use $\Delta_x f(X)=(f(X)-f(x))/(X-x)$. At a common zero set

$$
\mathcal D(X,Y)=
\frac{q(X,Y)q(Y,x)-q(Y,X)q(x,Y)}{(X-x)(Y-y)}.
$$

This is the polynomial determinant of divided differences, using the path $(x,y)\to(x,Y)\to(X,Y)$. At a triple it satisfies $L_z(\mathcal D)=0$. Here are details relating it to the squared-coordinate determinant. Write $q(X,Y)=X p(X^2,Y^2)$. On averaging over the signs of $X,Y$, with $U=X^2,V=Y^2$, the numerator after rationalization becomes

$$
UVp(U,V)p(V,s)-sVp(V,U)p(s,V)
$$

over $(U-s)(V-t)$. Replacing $s$ in front of the second product by $U$ gives the squared determinant times $U$ up to a nonzero scale. The difference is $V p(V,U)p(s,V)/(V-t)$. This is a multiple of $q(Y,X)$ with multiplier $Y p(s,V)/(V-t)$ of allowed degree because $p(s,t)=0$. Thus the difference integrates to zero. We may interchange $x,y$ in the full determinant test. Indeed switching the path changes the determinant by a combination of $q(X,Y),q(Y,X)$ with multipliers of degree at most $2m-3$. This follows by subtracting the divided-difference columns, which change by the same mixed divided-difference column times $Y-y$ and $-(X-x)$ up to a common sign. Thus we can and do assume $a\ge b$.

For $-1<X<1$ introduce the second Legendre solution

$$
Z_l(X)=P_l(X)\thinspace \mathrm{arctanh}(X)-I_\xi(\Delta_X P_l(\xi)),\qquad
T_l(X)=-(1-X^2) Z_l'(X).
$$

The ordinary Legendre recurrence holds for $Z_l$ from $l=1$ onward by orthogonality to 1. Its starting values are $Z_0=\mathrm{arctanh}(X)$ and $Z_1=X Z_0-1$. Differentiating the recurrence, or inducting from these values, gives the same Legendre equation and the identities

$$
(1-X^2)Z_l'=l(Z_{l-1}-XZ_l),\qquad
Z_{l+1}'=X Z_l'+(l+1)Z_l\quad(l\ge1).
$$

The Wronskian is $(1-X^2)(P_l Z_l'-P_l' Z_l)=1$, by the equation and the limit as $X\to1$ from below in the defining formula. Put

$$
U_i(x)=T_{2i}(x)+1-C_i/z,\qquad
K_l(x)=-u^2 Z_{2l}(x)-x/z\quad(l<m),
\qquad K_m(x)=\frac{T_{2m-1}(x)+x(1-N/z)}{2m}.
$$

Define $D_{kj}(y)$ by

$$
D_{kj}(y)=
\begin{cases}
T_{2k}(y)e_j(y)+1-C_k/z & j\le k,\ j<m,\\
-v^2 c_k(y)Z_{2j}(y)-C_k/z & k<j<m,\\
[C_k(1-N/z)+c_k(y)T_{2m-1}(y)]/(2m) & j=m .
\end{cases}
\tag{2}
$$

The determinant test becomes

$$
\begin{aligned}
0=u^2v^2 L_z(\mathcal D)
={}&\sum_{i,j,k,l} A_{ij}A_{kl}
\big[U_i(x)e_l(x)-c_i(x)K_l(x)\big] D_{kj}(y)\\
&-\gamma\big[q(1,x)-x q(x,1)\big].
\end{aligned}
\tag{3}
$$

To check this identity let $G_x=u^2 Z_0(x)+x/z$. The expressions $U_i(x),K_l(x)$ are $u^2\mu\Delta_x f-G_x f(x)$ for $f=c_i,e_l$ respectively. For the derivative case use integration by parts in $I\Delta_x P_{2i}'$, which gives $(1-P_{2i}(x))/u^2+\partial_x I\Delta_x P_{2i}$. For $K_m$ use $\sum_{l=0}^{m-1} w_l Z_{2l}=Z_{2m-1}'-x/u^2$ by telescoping. Likewise $D_{kj}(y)$ is $v^2\mu\Delta_y(c_k e_j)-G_y c_k(y)e_j(y)$. For $j\le k$ and $j<m$, integration by parts gives $v^2 I(c_k\Delta_y e_j)=1-e_j(y)$ by orthogonality. For $j>k$ and $j<m$, $I(e_j\Delta_y c_k)=0$. These give the first two branches. For $j=m$ sum them with weights $w_j/(2m)$. When $k<m$, the lower terms contribute $T_{2k}P_{2k+1}'+B_k$ before endpoint correction and division by $2m$. The upper terms give $-v^2 c_k(Z_{2m-1}'-Z_{2k+1}')$. The Wronskian combines $T_{2k}P_{2k+1}'+v^2 c_k Z_{2k+1}'$ into $-(2k+1)$, giving (2). For $k=m$ the same identity with $2k-1$ in place of $2k+1$ gives $2k$ instead of $-(2k+1)$, hence the same formula.

Expanding the determinant and applying the two univariate divided differences now gives the sum in (3). The subtractions involving $G_x$ cancel inside the first bracket. The extra term with $G_y$ vanishes by $q(x,y)=q(y,x)=0$. For the endpoint product use $u^2 E\Delta_x c_i=C_i-x c_i(x)$ and $u^2 E\Delta_x e_l=x(e_l(1)-e_l(x))$. The endpoint average times $u^2v^2$ is $q(1,1)[q(1,x)-xq(x,1)]$, again by the common zeros. Since $\kappa_z q(1,1)=\gamma$, this proves (3).

## 3. Bounds and oscillation

The following estimates are uniform when $a\ge b\ge c>0$. Constants may depend on $c$. For $n\ge1$,

$$
|P_n(x)|+|Z_n(x)|\lesssim (nu)^{-1/2},\qquad
u^2|P_n'(x)|+|T_n(x)+1|\lesssim\min\lbrace (nu)^{3/2},\sqrt{nu}\rbrace .
\tag{4}
$$

Here and below $\lesssim$ denotes an absolute constant multiple. To verify (4), for either solution $p$ put $Y=\sqrt{\sin\theta}\thinspace p(\cos\theta)$ and $K=(n+1/2)^2+1/(4\sin^2\theta)$. The Legendre equation gives $Y''+KY=0$. The quantity $Y^2+(Y')^2/K$ increases to $\pi/2$ by differentiation. Its terminal value is $O(1/n)$, since $|p_n(0)|\lesssim1/\sqrt n$ by the recurrence at zero and $p_n'(0)=n p_{n-1}(0)$ for $n\ge1$. More explicitly $|P_{2j}(0)|=b_j$ and $|Z_{2j+1}(0)|=1/((2j+1)b_j)$ where $b_j=4^{-j}\binom{2j}{j}$, and the other values vanish. These formulas give the value bound and the derivative bounds for $nu\ge1$. For $nu\le1$, integrate $((1-x^2)p_n')'=-n(n+1)p_n$ from $x$ to 1, using the value bound. The endpoint derivative limits after multiplication by $1-x^2$ are 0 and 1 respectively. The bound is $O(n^{3/2}(1-x)^{3/4})$, as required.

Here are consequences for the exceptional row and column.

$$
\begin{aligned}
|U_i(x)|+u^2|c_i(x)|&\lesssim\sqrt{iu},\\
\sum_i|\beta_i| |U_i(x)|&\lesssim u,\qquad
\sum_i|\beta_i| |c_i(x)|\lesssim 1/u,\\
|e_m(x)|+|K_m(x)|/u^2 &\lesssim 1/(u\sqrt a),\\
|D_{kj}(y)|&\lesssim \min\lbrace (kv)^{3/2},\sqrt{kv}\rbrace \quad(j<m),\\
\sum_k |\beta_k| |D_{kj}(y)|&\lesssim v\quad(j<m),\\
|D_{k,m}(y)|&\lesssim v^{-1}\sqrt{k/m},\qquad
\sum_k |\beta_k| |D_{k,m}(y)|\lesssim 1/\sqrt b.
\end{aligned}
\tag{5}
$$

For the $\beta$ estimates split the sum with weight $1/i^2$ at $i=1/u$ and use both bounds in (4). Also $C_i/z\lesssim (i/m)^2$. For $e_m$ use $2m e_m=x c_m-2mP_{2m}$. For $D_{kj}$ with $j\le k$ and $j<m$ use $|1-P_{2j}(y)|\lesssim (jv)^2$, by the derivative bound at the endpoint. For $k<j<m$ and $kv\le1$ use the stronger elementary bound $v^2|c_k|\lesssim(kv)^2$ with $|Z_{2j}|\lesssim1/\sqrt{jv}$. At $kv>1$ use (4) directly. The last line follows from (2), since $1-N/z=O(1/m)$ and $|T_{2m-1}(y)|\lesssim\sqrt b$. In particular the part summed against $\beta$ from $c_k$ is $O(\sqrt b/(mv))$.

We record three estimates for the ordinary entries $i,l<m$. First, on summing absolute values with a factor $\sqrt{i/m}$,

$$
\sum_{i,l<m} |A_{il}|\sqrt{i/m}
\left(|e_l(x)|+|K_l(x)|/u^2\right)\lesssim1/\sqrt a .
\tag{6}
$$

By (1) the weight $\sqrt{i/m}$ alone gives a bounded sum. For the Legendre factors use $l\ge m-i\ge1$ and $\sum_{i<m}1/\sqrt{i(m-i)}\le\pi$. For the endpoint term in $K_l/u^2$ use $1/(zu^2)\lesssim1/a^2$. Without the factor $\sqrt{i/m}$, the two sums of **row** absolute values satisfy

$$
\sum_{i<m}\left(\left|\sum_{l<m}A_{il} e_l(x)\right|
+u^{-2}\left|\sum_{l<m}A_{il} K_l(x)\right|\right)
\lesssim \frac{1+\log(2+a)}{\sqrt a}.
\tag{7}
$$

For $i\ge m/2$ use (6). For $i<m/2$ and $j=m-i$, the row sum on a constant is $\alpha_i(z-N)/(z-B_j)=O(i^{-2})$. For $l\ge j>m/2$ the values $P_{2l},Z_{2l}$ change by $O(u/\sqrt a)$ per index. Indeed use the neighboring-degree recurrence $p_{n+1}=x p_n-u^2 p_n'/(n+1)$ and (4), with $a$ bounded below. Subtract the value at $j$ before estimating the variation part of the row. This gives a bound by

$$
\frac{C}{\sqrt a}\left(i^{-2}+i^{-1}\min(1,iu)\right),
$$

whose sum gives (7).

The third estimate is for $a\to\infty$ with $b$ bounded. In (6), replace $\sqrt{i/m}$ by $h_i$ satisfying $|h_i|\lesssim\sqrt{i/m}$ and with successive changes $O_\epsilon(1/m)$ on $\epsilon m\le i\le (1-\epsilon)m$ for every fixed $\epsilon>0$. Then

$$
\sum_{i,l<m} h_i A_{il} e_l(x)=o(1/\sqrt a),\qquad
\sum_{i,l<m} h_i A_{il} K_l(x)/u^2=o(1/\sqrt a).
\tag{8}
$$

There is also a version with oscillations in the row index.

$$
\sum_{i,l<m} A_{il}
\frac{U_i(x)}{\sqrt a}e_l(y)=o(1),
\qquad
\sum_{i,l<m} A_{il}
\frac{u^2 c_i(x)}{\sqrt a}e_l(y)=o(1).
\tag{9}
$$

Here are details for these cancellation estimates. In (8) the two end regions in $i$ cost at most $O(\sqrt\epsilon/\sqrt a)$ by the sum in (6). In (9) they cost $O(\sqrt\epsilon)$ by (1) and (5). On the middle region $\alpha_i=O_\epsilon(1/m)$ with differences $O_\epsilon(1/m^2)$, and $\alpha_i/(z-B_{m-i})=O_\epsilon(1/m^3)$ with differences $O_\epsilon(1/m^4)$. These follow directly from the formulas since the gaps are of order $m^2$ and change by $O(m)$. For fixed $l$ the ordinary matrix tail in this region is consequently $O_\epsilon(1/m^2)$ with variation $O_\epsilon(1/m^2)$, including its single cutoff.

For $p=P$ or $Z$ the vector $(p_n,u p_n'/n)$ advances from $n$ to $n+1$ by a rotation of angle $\arccos x$ after multiplying the second component by $n/(n+1)$. For $\epsilon m\le n\le 2m+2$ its norm is $O_\epsilon(1/\sqrt a)$ by (4). Summing the two-step recurrence over any interval of even $n$ in this range, the telescoping ends and the $O(1/n)$ errors are $O_\epsilon(1/\sqrt a)$. Inverting identity minus the rotation by $2\arccos x$ costs $1/(2u)$. Thus partial sums of the vectors are $O_\epsilon(1/(u\sqrt a))$. In particular partial sums of $u^2 c_i/\sqrt a$ and $T_{2i}/\sqrt a$ are $O_\epsilon(1/u)$, by summation by parts with $2i u/\sqrt a$. The bounded shift in $U_i/\sqrt a$ contributes $O(1/\sqrt a)$ after averaging.

For (8) use these partial sums on the main diagonal $l=m-i$ with the slowly varying coefficient $\alpha_i h_i$. For each tail row apply them in $l$ against $w_l$ before summing in $i$. Both contributions are $O_\epsilon(1/(mu\sqrt a))$. The constant part of $K_l/u^2$ is $O(1/a^2)$ and harmless. For (9), $e_{m-i}(y)$ changes by $O(1/m)$ because $v=O(1/m)$ and the first-solution transfer is contractive. Use the partial sums in $i$ on the main diagonal against $\alpha_i e_{m-i}(y)$, and in each tail column against its coefficients. The resulting bound is $O_\epsilon(1/(mu)+1/\sqrt a)$. Taking the limit first in $a$ and then in $\epsilon$ proves (8) and (9).

## 4. The Wronskian at common zeros

First consider any sequence of common zeros with $a\to\infty$. After taking a subsequence either $b\to\infty$ or $b$ is bounded. Put

$$
\eta_x=u^2|c_m(x)|/\sqrt a,\qquad \eta_y=v^2|c_m(y)|/\sqrt b.
$$

Both are bounded by (4). Using $q(x,y)=0$, (6) with $x$ replaced by $y$, and the $\beta$ bound in (5) gives

$$
\eta_x\lesssim b^{-1/2}+\frac u{\sqrt a}|e_m(y)|
\lesssim b^{-1/2}+\frac{\sqrt a}{b^{3/2}}\eta_y.
\tag{10}
$$

Here $e_m(y)=y c_m(y)/(2m)-P_{2m}(y)$ was used in the last step. Interchanging coordinates gives the corresponding estimate on $\eta_y$. When $b\to\infty$, substitution into (10) gives $\eta_x\lesssim b^{-1/2}+b^{-3/2}+\eta_x/(ab)=o(1)$ and also $\eta_y=o(1)$.

When $b$ is bounded, use (8) on the ordinary part of $q(y,x)$ with $h_i=v^2 c_i(y)/\sqrt b$. Its required regularity follows from (4) and the transfer at $y$. Indeed the two-step change of the bounded first-solution vector on the middle region is $O_\epsilon(v+1/m)=O_\epsilon(1/m)$, and the multiplier $2iv/\sqrt b$ is bounded with change $O(1/m)$. The exceptional part costs $O(v |e_m(x)|/\sqrt b)=O(a^{-3/2})$ by (5). This gives the sharper $\eta_y=o(a^{-1/2})$. Returning to the first equation, (9) handles its ordinary part, and the exceptional part is bounded by

$$
O\left(\frac u{\sqrt{ab}}+\frac{\sqrt a}{b^{3/2}}\eta_y\right)=o(1).
$$

Thus again $\eta_x,\eta_y\to0$.

The Wronskian now gives

$$
P_{2m}(x)T_{2m}(x)=-1-u^2 c_m(x)Z_{2m}(x)=-1+o(1),
$$

and similarly at $y$. In particular

$$
|T_{2m}(x)T_{2m}(y)|\gtrsim\sqrt{ab}.
\tag{11}
$$

## 5. Dominance in the determinant

We show that the right side of (3) is $T_{2m}(x)T_{2m}(y)+o(\sqrt{ab})$ along this sequence. To avoid large endpoint terms we split the positive and negative sums differently. Here “positive” and “negative” refer only to their signs in (3).

First note $|q(1,x)|+|q(x,1)|=O(m^2)$. For $q(1,x)$ sum $C_i$ against (1) using $|e_l|\le1$ for $l<m$ and $|e_m|\le m$. For $q(x,1)$ use $|c_i|\le C_i$ and the same bounds. Thus the explicit term with $\gamma$ is $O(1)$. Also $K_0=-u^2 Z_0(x)-x/z$ is bounded.

**Positive sum.** In the positive sum take all of $j=m$ first. Use the last line of (2) and $q(y,x)=0$. The result is

$$
(\sum_i\beta_i U_i(x))\frac{1-N/z}{2m}\thinspace q(1,x)=O(1).
$$

**Negative sum.** In the negative sum take all of $k=m$ first. For every $j$, including $m$, one has $D_{mj}=T_{2m}(y)e_j(y)+(1-M/z)e_j(1)$ by the first branch of (2) and linearity. Thus $q(x,y)=0$ leaves just $-K_0(x)(1-M/z)q(x,1)=O(1)$.

Only the positive sum still has a contribution with $k=m$. Using $j<m$ and the preceding identity for $D_{mj}$, this contribution is

$$
T_{2m}(y)\left[ U_m(x)+\sum_{i,j<m}A_{ij}U_i(x)e_j(y)\right]
+O\big(\sqrt a/m^2\big).
$$

The error uses $\sum_{i,j<m}|A_{ij}|\sqrt{i/m}=O(1)$. The sum inside brackets is $o(\sqrt a)$ by (6) when $b\to\infty$, or (9) when $b$ is bounded. Since $U_m=T_{2m}+1-M/z$ this gives the desired leading term.

It remains to bound the following pieces.

**1.** For $j<m,\ k<m,\ l<m$ in both sums, first contract the ordinary row of index $k$ against $e_l(x)$ or $K_l(x)$. By (7) the sum over $k$ of the absolute row values, dividing the $K$ values by $u^2$, is $o(1)$. The factor $D_{kj}$ is $O(\sqrt b)$ and independent of $l$. The remaining sum of $|A_{ij}|(|U_i|+u^2|c_i|)$ over $j<m$, including $i=m$, is $O(\sqrt a)$ by (1) and (5). The result is $o(\sqrt{ab})$.

**2.** For $j<m,\ k<m,\ l=m$ in both sums, use $\sum_k|\beta_k||D_{kj}|\lesssim v$ from (5). The resulting total is bounded by

$$
O\left(\sqrt a\thinspace v\left(|e_m(x)|+|K_m(x)|/u^2\right)\right)
=O(v/u)=O(1).
$$

**3.** In the remaining negative sum $j=m,\ k<m$ the front factor is $\sum_i\beta_i c_i(x)=O(1/u)$. For $l=m$, (5) gives a total bound

$$
O\left(\frac1u\thinspace \frac u{\sqrt a}\thinspace \frac1{\sqrt b}\right)
=O(1/\sqrt{ab}).
$$

For $l<m$ apply (6) with the weight $|D_{k,m}|\lesssim v^{-1}\sqrt{k/m}$. The bound is

$$
O\left(\frac{u}{v\sqrt a}\right)=O\left(\frac{\sqrt{ab}}{b^{3/2}}\right),
$$

which suffices when $b\to\infty$. When $b$ is bounded use (8) with $h_k=vD_{k,m}(y)$. It obeys the required size bound by (5). Its successive differences on the middle region are $O_\epsilon(1/m)$ by (2), using the same first-solution transfer at $y$ as in Section 4 to bound the changes of $v^2 c_k(y)$. Thus (8) gives $o(u/(v\sqrt a))=o(\sqrt{ab})$.

All nonleading terms in (3) are therefore $o(\sqrt{ab})$. More precisely, at any such sequence of common zeros,

$$
u^2 v^2 P_{2m}(x)P_{2m}(y) L_z(\mathcal D)\longrightarrow 1
$$

by (4) and the two Wronskians. This excludes a sequence of triples with unbounded $a$ and proves the proposition.

## 6. Checks and scope

The proof is analytic. The [optional identity checks](identities.py) use only the Python standard library. With Python 3.10 or newer and assertions enabled, run

~~~sh
python3 -B identities.py
~~~

The expected output is “PASS 12 rational transfer tests”. These spot checks compare polynomial divided differences evaluated by exact moments with the three branches of (2), the formulas for $U,K$, and the corrected row expansion (1). Since the identities are algebraic once the free initial value of the second solution is fixed, the checks substitute a rational value for $Z_0$.

The proposition isolates the boundary scale without assuming the quotient remains positive along the path. See the [limiting argument](limit/limit.md).
