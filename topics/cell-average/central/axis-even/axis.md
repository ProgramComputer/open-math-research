# A simple axis intersection forces a negative weight at half degree 74 A [modified rule](../bend/bend.md) gives positive weights at this same parameter.

Reviewed obstruction to the even auxiliary polynomial in [the continuation argument](../path.md) for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). 26 December 2026 UTC. See the [review](review.md). No Lean or Rocq verification.

**Scope.** [Cui, Ding and Wu, Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20) asks whether a square attains the infimum over nonnegative polynomials. Any positive representation of the optimal square residual $L$ on the cell would suffice. A positive representation of $L$ must be supported on $q=0$, since $L(q^2)=0$. Requiring $B=0$ is an additional choice in the construction. This note rules out that choice at one parameter. The conjecture remains open.

Use $n=74$, corresponding to total degree $k=148$ or $149$. Take the normalization and notation of [the continuation argument](../path.md), in particular

$$
B(x,y)=F_{n+1}(b,y)-yF_n(a,x),\qquad
J=q_xB_y-q_yB_x,\qquad a=1/z,\quad b=t/z .
$$

Let $t_0=0.999999936$ and $t_1=0.999999937$. All decimal endpoints in this note are exact rationals.

**Proposition.** For each $t\in[t_0,t_1]$ there is exactly one root $s=s(t)$ of $q(x,0)$ in $(0.048985,0.048987)$. It varies continuously, with $B(s,0)=0$ and $J(s,0)>0$. Along this branch $W(s,0)$ is positive at $t_0$ and negative at $t_1$. In particular,

1. some $t_0<t<t_1$ gives a simultaneous zero of $q,B,W$ at a simple intersection of $q$ and $B$,
2. at $t_1$ there is no nonnegative cubature for $L$ exact through degree $2n$ supported on the common zeros of $q,B$.

The point stays strictly inside the square. The forced weight $W/J$ changes sign even though the intersection remains simple. The sign at $t_0$ alone gives no information about weights at the other nodes. We prove the sign change by reducing the bivariate determinant to one divided difference, then enclosing its values using [exact rational intervals](check_axis.py).

## 1. The determinant on the axis

Write $q(x,0)=\kappa Q(x)$ for a positive scaling $\kappa$ specified in Section 2. Put

$$
G(y)=F_{n+1}(b,y)/y,\qquad H(x,y)=G(y)-F_n(a,x),\qquad
T(s)=\mu_a\left(\frac{Q(x)-Q(s)}{x-s}\right).
$$

Here $G$ is a polynomial by parity, $B=yH$, and $\mu_h=I-hE$. If $Q(s)=0$, then

$$
W(s,0)=\kappa\thinspace \mu_b(G)\thinspace T(s),\qquad
J(s,0)=\kappa Q'(s)\big(G(0)-F_n(a,s)\big).
$$

To prove the first identity, expand the determinant defining $W(s,0)$. Its difference from $q(x,0)H(x,y)/(x-s)$ is

$$
q(x,y)\frac{H(s,y)-H(x,y)}{x-s}
+B(x,y)\frac{q(x,y)-q(s,y)-q(x,0)+q(s,0)}{(x-s)y}.
$$

The multipliers are polynomials of degrees at most $n-1$ and $n-2$. The two terms integrate to zero under $L$ by [the annihilation identities](../path.md#2-the-auxiliary-polynomial). In the remaining product, $H$ vanishes at all four corners. Thus $L=\mu_a\otimes\mu_b-abE\otimes E$ reduces to the product term. Orthogonality of $F_n(a,x)$ to $Q(x)/(x-s)$ under $\mu_a$ leaves exactly the claimed expression. Differentiating $B=yH$ proves the Jacobian identity.

To determine the sign of $\mu_b(G)$, test $F_{n+1}(b,y)$ against $(G(y)-G(0))/y$. Orthogonality gives

$$
G(0)\mu_b(G)=\mu_b(G^2)>0
$$

since $b<1/c_n$ and $G$ is nonzero of degree $n$. By the Legendre differential equation $P_n''(0)=-n(n+1)P_n(0)$. Using $P_{n+1}'(0)=(n+1)P_n(0)$ and the formula for $F_{n+1}$ gives

$$
G(0)=(n+1)P_n(0)\big(1-b(c_n-1)\big)<0 ,
$$

because $n/2=37$ is odd. Hence $W(s,0)$ has sign opposite to $T(s)$.

## 2. Computing the axis polynomial

Let $m=n/2$, $C_i=c_{2i}=(i+1)(2i+1)$, $C_{-1}=0$ and $M=C_m=2850$. The bound $z\ge M+t$ ensures that both univariate forms are positive definite through degree $n$. On even polynomials through degree $2i$, evaluation at 1 under $\mu_h$ is reproduced by

$$
U_i(h,x)=D_{2i}(x)/(1-hC_i),\qquad U_{-1}=0 .
$$

This follows by inserting the Legendre expansion of $D_{2i}$ into $I-hE$. Put $\Delta U_i=U_i-U_{i-1}$. The reproducer of evaluation at $(1,1)$ on the even-even block through total degree $n$ under $\mu_a\otimes\mu_b$ is

$$
R(x,y)=\sum_{i=0}^m\Delta U_i(a,x) U_{m-i}(b,y)
=\sum_{i=0}^m U_i(a,x)\Delta U_{m-i}(b,y).
$$

Indeed, each difference reproduces evaluation on the new orthogonal direction when the allowed degree increases by two. Both sums include exactly the product increments with index sum at most $m$.

By [the angular result](../angular.md), $q$ belongs to this block. Since $q(1,1)=1$ and $L(qh)=0$ for every $h$ in the block, $(\mu_a\otimes\mu_b)(qh)=ab h(1,1)$, giving $q=abR$. From the first sum at $(1,1)$, $z$ solves

$$
\sum_{i=0}^m
\frac{tz(4i+1)C_{m-i}}{(z-C_i)(z-C_{i-1})(z-tC_{m-i})}-1=0.
$$

Each summand is positive and strictly decreasing for $z>M$. The sum falls from infinity to zero before subtracting 1. Each term also increases with $t$. These facts give a unique root, continuous and increasing in $t$.

For the second sum, put $p_i=P_{2i}(0)$, so $p_0=1$ and $p_i=-(2i-1)p_{i-1}/(2i)$. Since $D_{2i}(0)=(2i+1)p_i$, define

$$
w_{-1}=0,\qquad w_j=\frac{(2j+1)p_j z}{z-tC_j},\qquad
d_i=\frac{(w_{m-i}-w_{m-i-1})z}{z-C_i}.
$$

Then $R(x,0)=\sum_i d_iD_{2i}(x)$ with $d_m>0$. We use $\kappa=ab d_m$ and

$$
Q(x)=\sum_{i=0}^m e_i P_{2i}(x),\qquad
e_i=(4i+1)\sum_{l=i}^m d_l/d_m .
$$

## 3. Exact certificate

With Python 3.10 or newer, run the following command in this directory. It uses only the standard library.

~~~sh
python3 -B check_axis.py
~~~

Expected output follows.

~~~text
PASS n=74. One simple axis branch, Q' < -100 and B_y < -1/100.
PASS T(left) < -15/10^6 and T(right) > 2/10^6.
~~~

The script uses closed intervals with rational endpoints. Multiplication takes the minimum and maximum of the four endpoint products. Each interval division checks a strictly positive lower endpoint before reciprocation. All bounds below include both ends of each interval.

| Parameter | Bracket for $z$ | Bracket for $s$ |
|---|---|---|
| $t_0$ | $[2855.608296632146,2855.608296632147]$ | $[0.04898605551,0.04898605552]$ |
| $t_1$ | $[2855.608298059905,2855.608298059906]$ | $[0.04898603892,0.04898603893]$ |

The function `secular` verifies opposite signs at the two ends of each $z$ bracket. Monotonicity then encloses $z$ on the full parameter interval by the outer endpoints. The function `coefficients` returns the $e_i$ of Section 2.

For the divided difference let $S_l(s)=I_x[(P_l(x)-P_l(s))/(x-s)]$. The sequence begins at $0,1$ and follows the Legendre recurrence for $l\ge1$, since $I(P_l)=0$ for $l\ge1$. The two endpoint values of the divided difference of an even polynomial have mean $s(Q(1)-Q(s))/(1-s^2)$. Thus `values` uses

$$
\begin{aligned}
Q'(s)&=\frac{1}{1-s^2}\sum_{i=1}^m 2i e_i(P_{2i-1}(s)-sP_{2i}(s)),\\
T(s)&=\sum_{i=0}^m e_i S_{2i}(s)-\frac{s(\sum_i e_i-Q(s))}{z(1-s^2)} .
\end{aligned}
$$

The function `check` first verifies $Q>0$ at the left end of the $s$ interval and $Q<0$ at the right end. It verifies $Q'<-100$ and $B_y<-1/100$ throughout. The first call covers the full parameter interval and $[0.048985,0.048987]$. This proves existence, uniqueness in that interval and continuity of the root, with $J>0$. The two further calls use the tighter boxes in the table. At the respective roots they give $T<-15/10^6$ and $T>2/10^6$.

Section 1 now gives the asserted sign change of $W$. At $t_1$, the determinant polynomial in the definition of $W$ vanishes at every other common zero and equals $J>0$ at this one. Its degree is at most $2n-1$. A nonnegative rule on the common zeros would give it a nonnegative integral, contradicting $W<0$. This proves the proposition.
