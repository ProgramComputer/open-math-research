# A finite exchange test for every directional weight at odd half degree

Partial theorem for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726), 26 December 2026. Agent-assisted research. The [independent review](review/README.md) passed. No Lean or Rocq verification.

**Theorem 1.** A square attains the optimum in [Cui, Ding and Wu, arXiv:2212.05045v1, Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20) on the ordinary total-degree space for every $-1\le\theta\le1$ and

$$
k\in\lbrace4m-2,4m-1\rbrace,\qquad 9\le m\le16.
$$

The result uses a numerical certificate with the arithmetic assumptions in Section 6. It gives explicit cases beyond the [earlier continuous calculation](../continuous/continuous.md). The [asymptotic theorem](../odd-close/near.md) gives no explicit cutoff.

The proof extends the [equal-weight exchange](../axis/finite/exchange-determinant.md) and [polynomial projection](../axis/finite/projection.md). The two new rows have different weights, different leading terms and different coefficients. However, multiplying the odd row by its own variable puts both rows in the same parity. They then reproduce the **same** endpoint functional below the top degree. Only one degree layer survives in their difference. This reduces the determinant to a sum with one factor from that layer.

The second idea is to project against a combination of Legendre value and derivative. The derivative keeps the projected top term positive as one weight goes to zero. Two corrections by multiples of the difference of the rows let us test the resulting polynomial on a whole triangle, without computing any roots of the rows. Sections 2–5 give a sufficient criterion at any fixed order. Section 6 verifies it at the stated orders. A uniform bound for all orders remains open.

## 1. From the original question to two even rows

Follow [the continuation proof](../path.md). After exchanging the original axes, put $t=(1-|\theta|)/(1+|\theta|)$ and $n=\lfloor k/2\rfloor=2m-1$. Let $I$ be the uniform probability integral on $[-1,1]$, $E$ the mean of the endpoint values, $C=I\otimes I$, $X_0=E\otimes I$ and $Y_0=I\otimes E$. Write

$$
z=\max_{0\ne q\in\mathbb P^n}\frac{(X_0+tY_0)(q^2)}{C(q^2)},\qquad
\mathcal L=C-(X_0+tY_0)/z .
$$

The continuation gives the desired claim if there are no interior triples $q=B=W=0$ for $0<t<1$. Here $q$ is the maximizing polynomial with odd-even parity and $q(1,1)=1$, $B$ is the even-even auxiliary polynomial with $B(1,1)=1$, and $W$ is the residual integral of their divided-difference determinant. Indeed the continuation then gives positivity of $\mathcal L$ on nonnegative tests through degree $2n+1$, including by a limit at $t=1$. In [Lemma 3.20 and (3.47), pp. 16–17](https://arxiv.org/pdf/2212.05045v1#page=16) this bounds the authors' ratio below by $1/((1+|\theta|)z)$, with $+\infty$ for a zero denominator. A maximizing square attains equality.

Use the notation

$$
C_i=i(2i+1),\quad B_i=(i+1)(2i+1),\quad
w_i=4i+1,\quad M=C_m,\quad N=B_{m-1},\quad
z=M+th,\quad \gamma=h(z-t),\quad \Gamma=\gamma t/z^2.
$$

Write $P_l$ for the Legendre polynomial normalized by $P_l(1)=1$, $p_i=P_{2i}$, $c_i=P_{2i}'$, and $S_i(X)=Xc_i(X)$. We identify even polynomials with polynomials in the squared variable $U=X^2$ or $V=Y^2$. For $a=1/z,b=t/z$ define

$$
W_i(X)=p_i(X)+\frac{a P_{2i-1}'(X)}{1-aB_{i-1}},\qquad
U_i(Y)=p_i(Y)+\frac{b P_{2i-1}'(Y)}{1-bB_{i-1}}.
$$

Here $W_0=U_0=1$, $B_{-1}=0$. The symbols $U_i$ refer only to this second family. For a polynomial $F$ even in each variable, let $\widehat F$ denote its expression in squared variables, so $\widehat F(X^2,Y^2)=F(X,Y)$. These polynomials have squared degree $i$, leading coefficient that of $p_i$, and are orthogonal to lower degrees under $\mu_a=I-aE$ and $\mu_b=I-bE$ respectively. This follows from endpoint reproduction by $P_{2i-1}'$ through squared degree $i-1$. All denominators are positive.

Set

$$
P=\gamma Xq,\qquad G=\gamma B .
$$

For $1\le i<m$ use $j=m-i$ and define

$$
A_i=\frac{t\gamma w_j}{(z-C_i)(z-t B_j)},\qquad
V_j=\frac{t\gamma w_i}{(z-t C_j)(z-B_i)} .
$$

Put $A_m=1$, $A_0=V_0=0$. The second top row requires two coefficients. With $D=z-tM$ and $S=\sum_{i=1}^{m-1}V_{m-i} C_{m-i}/(z-B_{i-1})$, put

$$
V_m=\frac{t\gamma}{z-1}-tS,\qquad
\ell_y=\gamma\frac{D-1}{z-1}-DS,\qquad \ell_x=0 .
$$

Then

$$
\begin{aligned}
P&=\sum_{i=1}^m A_i S_i(X) U_{m-i}(Y)+\ell_x p_m(X),\\
G&=\sum_{r=1}^m V_r S_r(Y) W_{m-r}(X)+\ell_y p_m(Y).
\end{aligned}
\tag{1}
$$

To verify this, regroup [the kernel rows](../aniso-odd/odd.md#1-rows-of-the-kernels) before introducing any exceptional column. For example, the bracket in a row of the first kernel is $(z-tB_{j-1})U_j/(z-tB_j)$. The top coefficient of $Xq$ becomes one after scaling. In the reverse kernel the top coefficient of $S_m(Y)$ after scaling is $\gamma t/(D(z-1))$. Its auxiliary gap is

$$
\lambda'=1-\frac{tM}{D(z-1)}-\frac{zS}{\gamma}.
$$

The orthogonal term contributes $\gamma\lambda'(t S_m+D p_m)/z$. This gives exactly $V_m,\ell_y$ above. In particular both are positive for $0<t<1$ by the gap in [the continuation proof](../path.md#2-the-auxiliary-polynomial).

## 2. Exchange and the squared determinant

**Lemma 2.** With $j=m-i$, define

$$
R_i=2iA_i-2jV_j+\ell_x\mathbf1_{i=m}-\ell_y\mathbf1_{i=0}.
$$

Then

$$
P-G=\sum_{i=0}^m R_i W_i U_{m-i}.
\tag{2}
$$

**Proof.** For every polynomial $H(U,V)$ of total degree through $m-1$, both $\mathcal L(PH)$ and $\mathcal L(GH)$ vanish. The multiplier of $q$ has ordinary degree at most $2m-1$ and the multiplier of $B$ at most $2m-2$. Both scaled rows equal $\gamma$ at the four corners. Thus $\mu_a\otimes\mu_b=\mathcal L+abE\otimes E$ gives $\Gamma H(1,1)$ on each product. The difference is product-orthogonal to all lower squared degrees, where the product measure is positive definite. Its top coefficients are those in (2) by the leading terms of (1). This proves the identity. $\square$

Reflect a triple to $0\le x,y<1$ in the original order. Here $y>0$ since $G(X,0)=\ell_y p_m(0)\ne0$. Write $s=x^2,w=y^2$. Then $\mathcal L$ kills the polynomial

$$
\frac{\widehat P(U,V)\widehat G(s,V)-\widehat G(U,V)\widehat P(s,V)}{(U-s)(V-w)}.
\tag{3}
$$

Indeed at a common zero the original determinant after scaling has numerator $\gamma^2[q(X,Y)B(x,Y)-B(X,Y)q(x,Y)]$ and denominator $(X-x)(Y-y)$. Rationalizing and averaging over both signs gives $y$ times (3), including when $x=0$. We divided only by the positive original second coordinate.

From now on order the coordinates so $x\ge y$. When they are exchanged, exchange the polynomial rows as well. In formulas (1)–(3) this replaces

$$
(a,b,A,V_\bullet,\ell_x,\ell_y,R_i)
\quad\text{by}\quad
(b,a,V_\bullet,A,\ell_y,\ell_x,-R_{m-i})
$$

and exchanges the two univariate families. We call the original second coordinate the modified one. The sign from reversing the divided-difference path is canceled by the row exchange. More explicitly, the two determinants differ up to sign by $\widehat G\Delta_{UV}\widehat P-\widehat P\Delta_{UV}\widehat G$ with mixed divided differences of squared degree at most $m-2$. The full functional $\mathcal L$ annihilates these terms by the same degree argument as in Lemma 2. Thus (3) holds in the new order. Write $d=-R_0=2mV_m+\ell_y$. Both $d$ and $R_m$ are positive.

## 3. A real projection

We first describe a one-variable calculation, at $x$ with weight $a$. Use the same definitions at $y$ with weight $b$. Put $u^2=1-x^2$. Choose

$$
\tau_x=\frac{1-x^2+2/m}{4m}
$$

if $x$ is the modified coordinate, and zero otherwise. Define $f_x=p_m(x)-\tau_x S_m(x)$. The projection uses $f_x$ as a multiplier, so there is no division by a Legendre value. The derivative in $f_x$ will contribute $\tau_x\ell_x$ at the modified top, where the coefficient of $S_m$ alone can be arbitrarily small.

Compute polynomials $\Theta_i,J_i$ downwards from $\Theta_m=1$, $J_m=-2m\tau_x$. For $1\le i\le m$ put $p=(2i-1)/(2i)$ and $r=(2i-2)/(2i-1)$ for $i>1$, $r=1$ for $i=1$. Use

$$
\begin{aligned}
\Theta_{i-1}&=(s-pu^2)\Theta_i+(1+p)s J_i,\\
J_{i-1}&=r[(ps-u^2)J_i-(1+p)u^2\Theta_i],\\
D_i^x&=\frac{a\Theta_i-(1-aC_i)J_i/\max(1,2i)}{1-aB_{i-1}}\qquad(0\le i\le m).
\end{aligned}
\tag{4}
$$

Superscripts indicate the evaluation variable. When applying a functional in a squared variable to an even polynomial we suppress its hat. For $H(U)$ let $\Delta_s H=(H(U)-H(s))/(U-s)$ and define

$$
\mathcal D_x H=D_0^x H(s)-f_x u^2\mu_a(\Delta_s H).
$$

**Lemma 3.** We have

$$
\mathcal D_x W_i=D_i^x,\qquad
\mathcal D_x S_i=\Theta_i^x-(1-a C_i)f_x,\qquad
\mathcal D_x p_m=\tau_x+a f_x.
\tag{5}
$$

**Proof.** Use the real second Legendre solution $Z_n$ and derivative notation $T_i=-(1-x^2)Z_{2i}'$ in the [finite exchange determinant](../axis/finite/exchange-determinant.md). First assume $0<x<1$. Put $Z_\ast=Z_{2m}(x)-\tau_x x Z_{2m}'(x)$. The recurrence in (4) gives

$$
\Theta_i=-f_x T_i-u^2 Z_\ast c_i(x),\qquad
-\frac{J_i}{\max(1,2i)}
=\frac{u^2}{x}\big(f_x Z_{2i}(x)-Z_\ast p_i(x)\big).
$$

Indeed transfer the Legendre state $(F_n,u F_n'/\max(1,n))$ from degree $2i$ to $2m$ as in [the projection proof](../axis/finite/projection.md#1-the-polynomial-projection). A single step rotates by $\arccos x$ after multiplying the second entry by $n/(n+1)$, with multiplier 1 for $n=0$. The row $(1,-2m\tau_x x/u)$ at the top acts on the two states as $f_x,Z_\ast$. Multiplication backwards by each pair of steps gives the row $(\Theta_i,x J_i/u)$ in (4). The Wronskian $u^2(p_i Z_{2i}'-c_i Z_{2i})=1$ gives the identities.

In particular $D_0^x=a f_x+u^2(f_x Z_0-Z_\ast)/x$. Substitution in the univariate divided differences of [the exchange proof](../axis/finite/exchange-determinant.md#proof) gives

$$
\mathcal D_x p_i=a f_x+u^2(f_x Z_{2i}-Z_\ast p_i)/x,\qquad
\mathcal D_x S_i=-f_x(T_i+1-aC_i)-u^2 Z_\ast c_i.
$$

For the first equality one may also use $Z_{2i}=p_i Z_0-I(\Delta_x p_i)$ and reflection. For the second use $S_i=2i p_i+P_{2i-1}'$. Substituting $W_i=((1-a C_i)p_i+a S_i)/(1-aB_{i-1})$ proves (5). Both sides are polynomial in $s$, so the endpoints follow too. $\square$

Put $H_r=V_r\Theta_r^y+\tau_y\ell_y\mathbf1_{r=m}$ and $h_l^x=w_l/(1-a B_l)$ for $0\le l<m$. A useful coefficient identity for $l=m-r$ is

$$
V_r(1-b C_r)-b\ell_y\mathbf1_{r=m}=\Gamma h_l^x .
\tag{6}
$$

For inner rows it follows from (1). At the top in the original order use $(z-t M)V_m-t\ell_y=t\gamma/(z-1)$. In the reversed order use $1-M/z=\Gamma/(1-t/z)$.

For $j<r$, (5) and (6) give the paired entry

$$
\mathcal D_y\left(U_j[V_r S_r+\ell_y p_m\mathbf1_{r=m}]\right)
=U_j(y)H_r-f_y\Gamma h_l^x U_j(1).
\tag{7}
$$

In detail $S_r=2r p_r+P_{2r-1}'$ reproduces endpoint evaluation under $I$ on squared degrees below $r$. On $\Delta_w U_j$ the polynomial in brackets therefore acts under $\mu_b$ by (6) times endpoint evaluation. Multiplication by $1-w$ gives $U_j(1)-U_j(y)$ in the extra term of the product rule. This proves (7).

## 4. Collapse of the determinant

Abbreviate $W_i=W_i(x)$, $U_j=U_j(y)$, $D_i=D_i^x$, $E_j=D_j^y$, and set $\Xi_{il}=D_i W_l-W_i D_l$. In sums take $j=m-i$, $r=m-l$.

**Proposition 4.** Every triple satisfies

$$
0=\mathcal M=\sum_{0\le l<i\le m}
\Xi_{il}\left[R_i U_j H_r-R_l V_j S_j(y) E_r\right].
\tag{8}
$$

**Proof.** Apply $\mathcal D_x\otimes\mathcal D_y$ to the numerator of (3). It vanishes on either evaluation line $U=s$ or $V=w$. Thus the product contraction equals the product integral of (3) multiplied by $f_x f_y(1-s)(1-w)$. Since $\mathcal L$ kills (3), this equals the endpoint correction

$$
\Gamma f_x f_y [G(x,1)-P(x,1)] .
\tag{9}
$$

For the other evaluation of the contraction, replace $P$ by $P-G$ in the numerator. The cross product of $G$ with itself cancels. Insert (2) for the difference and (1) for $G$. After the first transfer the terms are indexed by $i,l$ with multiplier $R_i\Xi_{il}$. For $i>l$ apply (7). For the opposite order, interchange $i,l$ in the sum. The higher index in the second variable is now $r>j$. Orthogonality gives $\mathcal D_y(U_r S_j)=E_r S_j(y)$ because the extra divided difference has degree less than $r$. The row with $j=0$ is zero. This gives (8) plus the endpoint terms of (7).

For those terms use

$$
\sum_{l<i} h_l^x\Xi_{il}=-f_x(W_i(1)-W_i(x)).
$$

Indeed $\sum_{l<i} h_l^x W_l(X)=P_{2i-1}'(X)/(1-a B_{i-1})$ reproduces endpoint evaluation below degree $i$ for $\mu_a$. Apply $\mathcal D_x$ to its product with $W_i(X)$ in the two possible orders. Orthogonality removes the divided difference of the lower factor in one order and reproduction evaluates the other difference at the endpoint in the other. The extra terms of (7) therefore sum to

$$
\Gamma f_x f_y \sum_i R_i(W_i(1)-W_i(x))U_{m-i}(1).
$$

By (2) and $P(1,1)=G(1,1)$ this is exactly (9), proving the cancellation. $\square$

## 5. A polynomial test on the whole triangle

Direct projection (8) can change sign away from the nodes. The two equations $P=G=0$ permit a better extension. First remove the $l=0$ term containing $D_0$. Next use exchange to replace $R_m W_m$ in the terms with $i=m$. Finally turn the result into a polynomial test by choosing two multiples of $P-G$ which suppress large endpoint contributions.

Let $T=P(x,y)-G(x,y)=\sum_{i=0}^m R_i W_i U_{m-i}$. Set $\alpha_i=(1-aN)/(1-a B_{i-1})$. Below, single sums run over $1\le i<m$ with $j=m-i$. Write

$$
\begin{aligned}
\mathcal A&=R_m D_m+\sum R_iD_i U_j,\\
\mathcal B&=H_m+\sum W_i H_j,\qquad
\mathcal C=\sum \alpha_i H_j,\qquad \mathcal Q=\sum D_i H_j,\\
\mathcal J&=\sum D_i[V_j S_j(y) E_m-H_j U_m],\\
\mathcal E&=-\frac{d\Gamma}{(1-a)(1-bN)}D_0 f_y,\\
\mathcal K&=\sum_{1\le i<l<m} R_i\Xi_{il}
[V_r S_r(y) E_j-U_j H_r].
\end{aligned}
$$

Use $\rho=1-x^2$ in the original order and $\rho=0$ in the reversed order. Our test is

$$
F=\mathcal A(\mathcal B-T\mathcal C/R_m)+\mathcal E
+d\mathcal J+\mathcal K-\rho T\mathcal Q .
\tag{10}
$$

**Proposition 5.** If $F>0$ on $0\le y\le x\le1$ in both orders for all $0<t<1$, there is no interior triple at this order.

**Proof.** In fact there is an identity at arbitrary points,

$$
\mathcal M=F+
T\left(\mathcal A\mathcal C/R_m+(\rho-1)\mathcal Q\right)
-D_0[T H_m+dG(x,y)E_m].
\tag{11}
$$

To verify it, first take $l=0$ in (8). Its terms with $D_i$ give $\mathcal A H_m+d\sum D_i V_j S_j(y) E_m$. In its terms with $D_0$, use

$$
\sum_{i=1}^m R_i W_i U_j=T+dU_m,\qquad
\sum_{i=1}^{m-1} W_i V_j S_j(y)=G(x,y)-V_m S_m(y)-\ell_y p_m(y).
$$

The remaining top bracket reduces to

$$
U_m H_m-(V_m S_m(y)+\ell_y p_m(y))E_m
=\frac{\Gamma f_y}{(1-a)(1-bN)}.
$$

This follows from $E_m=(b+\tau_y(1-bM))/(1-bN)$, $U_m=((1-b M)p_m(y)+b S_m(y))/(1-bN)$ and (6). This gives $\mathcal E$ and the last term of (11).

Next $i=m,l>0$ contributes $R_m D_m\sum W_l H_r-R_m W_m\mathcal Q$. Replace $R_m W_m$ by $T+d U_m-\sum R_i W_i U_j$. The term $-d U_m\mathcal Q$ completes $d\mathcal J$. The double sum from this substitution is $\sum_{i,l}R_i W_i U_j D_l H_r$ over inner indices. For $i>l$, the first term of (8) changes the factor $W_i D_l$ to $D_i W_l$. For $i=l$ no change is needed. For $i<l$ making the same replacement leaves $-R_i\Xi_{il} U_j H_r$. The other inner term of (8), with indices interchanged, adds $R_i\Xi_{il} V_r S_r(y) E_j$, giving $\mathcal K$. The replaced terms complete $\mathcal A\mathcal B$. The remaining term $-T\mathcal Q$ gives (11) on expanding (10). At every triple $T=G=0$, so (8) proves the proposition. $\square$

The correction in $\mathcal B$ amounts to replacing $W_i$ by $W_i-\alpha_i T/R_m$. The $S_m(x)$ contribution from $W_m(x)$ then has precisely the denominator $1-a B_{i-1}$ of the lower $W_i$. This cancels the long derivative sum, leaving only differences of derivatives. The last correction in (10) replaces $d U_m$ inside $d\mathcal J$ by $d U_m+\rho T$. In the original order it therefore suppresses the large $d U_m$ term near $x=0$. These choices affect only the size of the expression away from the common zeros.

### Why the uncorrected inequality fails

Here is an obstruction even at $m=2$. Take $t=0$ by continuity, $h=1$ and the original order. Then $A_m=1$, $V_m=0$, $\ell_y=M$, and all inner $R_i,A_i,V_i$ vanish. Formula (8) becomes $2m M\tau_y(D_m-W_m(x)D_0)$, whereas (10) is $M\tau_y$. For $x=9/10$, $y=1/2$, [the exact check](exact.py) gives $-1786041173/2048000000$ for (8). The sign persists for sufficiently small positive $t$ by continuity. This refutes only positivity of the direct extension on the whole triangle.

## 6. Covering a continuum of weights

The [interval checker](cert.cpp) uses a trigonometric grid for the two spatial variables. It covers the third variable by intervals, including the approach to both endpoints.

### 6.1 Spectral parameter

In the original order the endpoint equation $P(1,1)=\gamma$ gives

$$
\frac{M}{h(z-t)}
+t\sum_{i=1}^{m-1}\frac{w_j C_i z}{(z-C_i)(z-t B_j)(z-t B_{j-1})}=1,\qquad j=m-i.
\tag{12}
$$

For fixed $0\le t\le1$ the left side strictly decreases in $h>0$ since $z=M+th$. At zero weight this equation gives $h=1$. At positive weights $h=(z(t)-M)/t$ increases weakly because $z(t)$ is the maximum of affine functions and $z(0)=M$. The extension is continuous at zero by (12), since $h$ stays bounded by its value at one and all the inner gaps stay bounded below. Thus enclosing the two endpoint roots encloses every root on a weight interval.

The function `root` proposes a value by 37 bisections between $.5$ and $5$. Only the final sign tests are used in the proof. They bracket the exact root between the last two retained trial values enlarged by $10^{-8}$ in each direction. The original dyadic interval has final width $4.5\cdot2^{-37}$. The trials and midpoints are exact dyadics. The radius allowance $10^{-7}$ in `cover` therefore includes both sign-test points and the rounding of the last two additions of the offsets. The code starts with 128 equal intervals in $t$. If the spatial estimate is insufficient it bisects the current interval and covers both children. The observed maximum depth was 13, below the enforced limit of 25. The endpoints, centers and radii of the weight intervals are exact dyadics.

### 6.2 Spatial sampling

In $s=x^2,w=y^2$ the polynomials $W_i,U_i,S_i$ have degree $i$ in their variable. By (4), $D_i,E_i,\Theta_i,J_i$ have degree at most $m-i+1$ in their variable. The residual $T$ has total degree at most $m$. The factor $\mathcal A$ has total degree at most $2m-1$ and degree at most $m-1$ in $w$. The degrees of $\mathcal B$ are at most $2m-1$ and $m$, respectively. The product $T\mathcal C$ has total degree and degree in $w$ at most $2m$. For $\mathcal K$, each $\Xi_{il}$ has degree at most $2m$ in $s$ and its partner degree at most $2m$ in $w$. The other products in (10) have total degree at most $2m+3$ and degree at most $2m+1$ in $w$. Thus $4m+3,3m+2$ bound the total degree and the degree in $w$ of $F$.

Set $x=\cos(\phi/2)$ and $y=x\cos(\psi/2)$ for $0\le\phi,\psi\le\pi$. This covers the entire triangle and gives an even trigonometric polynomial of degrees bounded by $n_x=4m+3$, $n_y=3m+2$. Use $4n_x,4n_y$ equal subintervals of the two angle intervals. The [spatial sampling bound](../axis/finite/sampling.md#a-grid-certificate) applies without an approximation error. For each real constant $c$,

$$
\left(1-\frac{\pi^2}{128}\right)^2 \max |F-c|\le\max_{\mathrm{grid}} |F-c|.
$$

Indeed the one-variable second derivative is bounded by the squared degree times the supremum norm. At an absolute extremum the first derivative vanishes, so Taylor's inequality at the nearest node gives one factor. Apply the inequality successively in the two variables.

On each accepted weight interval the program checks that the global upper and lower grid enclosures satisfy $U<11L$. The rounding of this final comparison permits the relaxed exact ratio $U/L<11.1$ with $L>0$. The reported smallest lower endpoint exceeds $.32$, so no subnormal comparison is involved. In particular taking $c=(U+L)/2$ for the exact bounds gives

$$
\frac{\max_{\mathrm{grid}} |F-c|}{c}
\le\frac{11.1-1}{11.1+1}<\left(1-\frac{\pi^2}{128}\right)^2 .
$$

Thus $F>0$ on the continuous domain.

### 6.3 Implementation and arithmetic

The program evaluates (4) inside `Geometry`, using the even Legendre expansion for $P_{2i-1}'$ and the odd expansion for $c_i$. The code names `xw,xd` are the coefficients of $\Theta_i,-J_i$ in $D_i$, and likewise for `yw,yd`. The inner coefficients $R_i$ in `Coef` use

$$
R_i=\frac{t\gamma w_iw_j}{(z-B_i)(z-t B_j)}
\left[\frac1{2w_j}-\frac1{2w_i}
+\frac{2t C_j}{w_j(z-t C_j)}-\frac{2 C_i}{w_i(z-C_i)}\right]
$$

before reversal, by expanding $2i A_i-2j V_j$. In `projected`, $\mathcal K$ is computed by four prefix sums as in [the equal-weight calculation](../axis/finite/sampling.md). Just before processing index $l$ they are sums over $1\le i<l$ of

$$
R_i(D_i E_j, D_i U_j, W_i E_j, W_i U_j),\qquad j=m-i .
$$

The program uses IEEE binary64 round to nearest with gradual underflow, without contraction or reassociation. It uses the ball operations and Taylor cosine from [the equal-weight grid proof](../axis/finite/sampling.md#a-worked-certificate-at-m9). For clarity, for balls $(a,r),(b,q)$ the exact radius formulas before rounding are $r+q$ for a sum or difference, $r(|b|+q)+|a|q$ for a product, and $(r+|a/b|q)/(b-q)$ for a quotient. The quotient is used only after checking $b>2q$ and $b>.01$. A computed midpoint $x$ and computed radius $p$ give the stored radius

$$
(p+4\cdot10^{-16}|x|)(1+10^{-12})+10^{-280}.
$$

The first added term covers the midpoint error, using relative error at most $2^{-52}$ and absolute subnormal allowance $10^{-307}$. The positive radius expressions need fewer than 20 rounding factors, including substitution of the computed midpoint in the division radius. The sole denominator subtraction retains $b-q>.005$, so the relative loss is below $10^{-14}$. Every stored midpoint and radius is checked to be below $10^{20}$ in magnitude. Even an absolute subnormal error multiplied by $10^{20}$ and divided by $.005$ costs below $10^{-284}$. These losses fit the padding. The cosine uses a ball about $\pi$ of radius $10^{-15}$ as in that proof. On $[0,\pi/2]$ the degree-30 cosine series has remainder below $1.571^{32}/32!<10^{-26}$. The exact endpoints are handled directly.

### 6.4 Reproduction

Use Python 3.10 or newer and Clang with C++17. Keep assertions enabled and use the arithmetic assumptions above. From this directory run

```sh
python3 -B exact.py
for m in 9 10 11 12 13 14 15 16
do
    clang++ -std=c++17 -O3 -ffp-contract=off -DORDER="$m" cert.cpp -o cert-run || exit 1
    ./cert-run || exit 1
done
```

[The optional rational checker](exact.py) builds monomials from Rodrigues coefficients. For $2\le m\le10$ it checks (2), the transferred moments, the endpoint cancellation before imposing the spectral equation, and (11) at 90 rational inputs including zero and unit coordinates. It retains the nonzero residuals away from common zeros. These tests help detect algebraic mistakes and do not enter the spatial certificate.

I used Python 3.13.5 and Apple Clang 21.0.0 on arm64 macOS. The interval checker reports one pass in each order for every $m$. The table lists counts of accepted intervals. The last column is an upper bound rounded up on the largest reported grid ratio across the two orders.

| $m$ | Original | Reversed | Ratio below |
|---|---:|---:|---:|
| 9 | 171 | 217 | 10.872 |
| 10 | 177 | 232 | 10.895 |
| 11 | 182 | 251 | 10.889 |
| 12 | 185 | 268 | 10.918 |
| 13 | 191 | 283 | 10.979 |
| 14 | 198 | 302 | 10.997 |
| 15 | 206 | 322 | 10.822 |
| 16 | 213 | 337 | 10.884 |

This proves positivity in Proposition 5 under the stated arithmetic assumptions. The continuation argument in Section 1 proves Theorem 1.
