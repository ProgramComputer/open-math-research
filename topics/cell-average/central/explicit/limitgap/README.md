# An effective radial comparison for both even projections

Supporting argument for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). [Independent agent-assisted review](review.md) passed. No Lean or Rocq verification.

Take the [fixed-angle extensions](../compact/analytic.md#1-which-quantity-to-continue) of the [two projected tests](../projection.md). Throughout, $N=2m+1=n+1$ is odd, $N\ge2^{20}$, $0<t\le1$, $0<\delta\le6$ and $1\le A,B\le513$. We use the same explicit formulas even when the independent $\delta$ is below the interval used for interpolation. Thus $s=\cos(A/N)$ and $r=\cos(B/N)$. Write $Y_N$ for the test in the selected order, $p=P_N(s)$ and

$$
\epsilon=1/N,\qquad L=\log N,\qquad
\rho=\frac{\delta(z-t)}{d(z-1)},\qquad
d=\delta+(1-t)N(N+1)/2,\qquad z=N(N+1)/2+\delta .
$$

We reserve $L$ here for the logarithm. The vertical length called $L$ in the projection is denoted by $L_N$ below.

**Theorem 1.** For either of the orders specified below and the radial integral $I$ in (1),

$$
\left|\frac{Y_N-1-\rho}{\delta}-I\right|
\le \epsilon(120 L^2+3200 L+25000).
$$

If $\delta$ is the secular root, put

$$
\Lambda(t)=1-t\int_0^1\frac{2h}{(1+h)^2(1-t(1-h)^2)}\thinspace dh .
$$

Then

$$
\left|\frac{Y_N}{1+\rho}-1-\frac{tI}{\Lambda(t)}\right|
\le \epsilon(340 L^2+10000 L+75000).
$$

The latter error is below $.074$ for $N\ge2^{22}$. This reduces the tail sign question to a fixed integral. The theorem alone gives no sign certificate.

**Application.** In a possible triple with coordinates in the open positive quadrant, [localization](../sharpen/README.md) gives $1<Nu,Nv<512$. Here $Nu=N\sin(A/N)$ and $Nv=N\sin(B/N)$. Thus $1<A,B<513$ by monotonicity on the first quadrant and $N\sin(513/N)>512$. At such a simultaneous zero the selected projected test must vanish. It therefore suffices to bound the radial expression from below by more than the indicated error.

The correction $\rho$ stays explicit because it can change by order one when $1-t$ is of order $N^{-2}$. The secular equation supplies the same factor $1+\rho$ in front of the integral. Thus the final comparison holds through the transition at equal weights.

## 1. The radial integral

For angle $c$ and terminal vector $V$, solve backwards on $0<x\le1$ for the two components of $T_c(x)V$ by

$$
H'=c Q,\qquad Q'=Q/x-c H,\qquad (H(1),Q(1))=V .
$$

Subscripts on $H,Q$ denote the terminal vector. The relevant angle will be specified. Let $p_c(x)=J_0(cx)$ and $q_c(x)=J_1(cx)$, where $J_0,J_1$ are Bessel functions of the first kind. Equivalently these are the regular solution of $p_c'=-c q_c$, $q_c'=c p_c-q_c/x$, with values $1,0$ at zero. Set

$$
d_\ast=(1-t)B/2,\qquad L_\ast^2=t^2+d_\ast^2,\qquad
U=(t,d_\ast)/L_\ast^2,\qquad
\beta_\ast=(t p_B(1)-d_\ast q_B(1))/L_\ast^2 .
$$

Use $a,b$ solely for the row and column angles. The row terminal vector is $R$, and $C,E$ are column terminal vectors. On $A=B$ either order is allowed, with its own integral.

| Order | $(a,b)$ | $(\alpha',\alpha)$ | $R$ | $C$ | $E$ |
|---|---|---|---|---|---|
| First, $A\ge B$ | $(A,B)$ | $(1,t)$ | $(1,0)$ | $U$ | $\beta_\ast(-d_\ast,t)$ |
| Second, $B\ge A$ | $(B,A)$ | $(t,1)$ | $U$ | $(1,0)$ | $(0,p_A(1))$ |

For $h+l=1$ put

$$
J(h)=(1-\alpha'h^2)/2,\quad K(l)=(1-\alpha l^2)/2,\quad
\kappa(h)=\frac{l}{2J(h)K(l)},\quad
D(h)=h q_a(h)/a .
$$

Define the column function $Z_V(l)=b Q_V(l)/l+\alpha H_V(l)/K(l)$ at angle $b$. The integral is

$$
I=\int_0^1 \kappa(h) f(h)\thinspace dh,\qquad
f(h)=H_R(h)Y(l)+D(h)Z_C(l),\qquad Y(l)=Z_E(l)/b ,
\tag{1}
$$

where $H_R$ uses angle $a$. A convenient form without a subtraction near $l=1$ is

$$
Y(l)=\frac{b}{K(l)}\int_l^1 K(y)H_E(y)\thinspace \frac{dy}{y}.
\tag{2}
$$

Indeed $(K Z_E)'=-K b^2 H_E/l$ and the limiting value of $K Z_E$ at one is zero in both orders. Use limits or improper integration at the endpoints for every weight. The first order has $J(1)=0$ and the second has $K(1)=0$ even when $t<1$. Integrability follows from the estimates below.

## 2. Proof of the comparison

There are three error estimates.

1. [Transfer estimates](transfer.md) compare the discrete rotations and contractions with the radial differential system. Symmetric splitting of each rotation makes the local error summable even near the bottom of the transfer.
2. [Mixed sums](mixed.md) control the two sums jointly. Formula (2) has a discrete counterpart needed for the columns close to their terminal degrees. The error in $(S_1+S_2)/\delta$ relative to $I$ is bounded by $\epsilon(120L^2+3200L+20000)$.
3. [Leading terms and the secular equation](leading.md) give $|B_0-1-\rho|\le5000\delta\epsilon$ and, at the secular root, $\delta/(1+\rho)\le2.81$ and $|\delta/(1+\rho)-t/\Lambda(t)|\le (170+40L)\epsilon$.

Adding the first two parts of the determinant gives the first claim since $Y_N=B_0+S_1+S_2$. The mixed bounds give $|I|\le25$, so multiplying the first claim by $\delta/(1+\rho)$ and using the secular comparison gives the second. The displayed upper bounds decrease with $N$ in this range.

## Reproduction and scope

The argument uses analytic bounds. Run the optional arithmetic check with Python 3 and assertions enabled.

~~~sh
python3 -B check.py
~~~

It checks the numerical majorants and prints the resulting tail tolerances. It does not certify the sign of the integral or test the finite orders.
