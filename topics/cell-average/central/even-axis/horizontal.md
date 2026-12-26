# An axis exclusion uniform in the directional weights

Partial result for [Cui, Ding and Wu, Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20) and [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726), 26 December 2026. [Independent agent-assisted review](review/README.md) passed. No Lean or Rocq verification.

**Theorem 1.** Take even half degree $n=2m$, $0<t\le1$, and the [modified auxiliary polynomial](../bend/bend.md) with $e=t/(2n)$ or $e=1/(2n)$. For all sufficiently large even $n$, uniformly over $t$, there is no simultaneous zero

$$
q(s,0)=B_e(s,0)=W_e(s,0)=0,\qquad -1<s<1.
$$

The [unmodified rule](../axis-even/axis.md) can lose a positive weight at a simple intersection on this very axis. Taking $e=t/(2n)$ keeps the [starting rule](../path.md) and removes this whole axis as a source of obstructions in large degrees. The theorem gives no explicit cutoff. The continuation still requires control of the other points in the square.

## 1. The two competing oscillations

Write $s=\sin\phi$ and $u=\cos\phi$. By symmetry take $0\le\phi<\pi/2$. A normalized Legendre derivative of degree $n$ behaves near the axis center like $\cos((n+3/2)\phi)$. A constant competes with this cosine, and at equal weights their leading amplitudes agree. Near an odd multiple of $\pi$ the leading approximation has a double root. An absolute error estimate on the remaining terms loses too much there.

Two facts resolve the cancellation. First, the axis polynomial has two groups of coefficients, symmetric to leading order under the reflections $j\mapsto m-j$ and $j\mapsto m-1-j$. Pairing each group expresses the small real part of its oscillation by the imaginary part with a **different phase shift** for each group. Second, changing the auxiliary polynomial moves the coefficient of $\phi$ in the weight test. We need this coefficient on a particular side of $1/2$. Its value is computed in Section 5.

Use $z,a=1/z,b=t/z,P_i,F_i,\mu_a$ from the [continuation argument](../path.md). Put

$$
C_j=(2j+1)(j+1),\quad M=C_m,\quad
\delta=z-M,\quad d=z-tM,\quad
\rho=\frac{\delta(z-t)}{d(z-1)}.
$$

Then $\delta\ge t$ by the square test in that argument, and $0<\rho\le1$ since $d(z-1)-\delta(z-t)=z(M-1)(1-t)$.

**Lemma 2.** As $n$ grows, $\delta$ is bounded uniformly. Along any sequence with $\rho\to R>0$,

$$
t\to1,\qquad
\delta\to(1+R)D,\qquad d\to(1+R)D/R,
\qquad D=(2/3-(4/9)\log 2)^{-1}.
$$

If $\rho\to0$ then $d\to\infty$.

**Proof.** The [scalar equation](../axis-even/axis.md#2-computing-the-axis-polynomial), whose derivation uses only the even block, gives

$$
1=\sum_{j=0}^m
\frac{tz(4j+1)C_{m-j}}
{(z-C_j)(z-C_{j-1})(z-tC_{m-j})},\qquad C_{-1}=0.
$$

At $t=1$ and fixed positive $z-M$, both end terms tend to $1/(z-M)$ each. For $0<j<m$ the terms are bounded by $K/m$ for an absolute $K$. Indeed the first two denominator factors are at least $2m(m-j)$, the third at least $2mj$, and $C_{m-j}\le6(m-j)^2$. The rescaled summands converge on compact subintervals of $h=j/m\in(0,1)$ to $2/((1+h)^2(2-h))$. Thus the interior sum tends to $1/3+(4/9)\log 2$. By decreasing dependence on $z$ the solution has $z-M\to 2D$ for $t=1$. Monotonicity in $t$ gives the uniform upper bound. Bounded $d$ forces $t\to1$ and hence $\delta\ge t$ bounded away from zero. This proves the assertion when $R=0$. For $R>0$, $d$ is bounded. On subsequences with converging $\delta,d$ the same interior limit applies, while the two endpoints contribute $1/d$ and $1/\delta$ in the limit. Solving with $\delta/d\to R$ proves the lemma.

## 2. An exact pair of scalar tests

Set $N_j=2j+1$, $\lambda_j=2j+3/2$ and

$$
\xi_j=P_{N_j}'(0)=(-1)^j l_j,\qquad
l_j=(2j+1)4^{-j}\binom{2j}{j}.
$$

For $i+j=m$ or $m-1$ put

$$
A(j,i)=\frac{\delta(z-t)}{l_m}
\frac{l_j l_i}{(z-C_j)(z-t C_i)},\qquad
\alpha_j=A(j,m-j),\qquad
\beta_j=A(j,m-1-j)
$$

with $\beta_m=0$. Write $w_j=\alpha_j+\beta_j$. In particular $\alpha_m=1$, $\alpha_0=\rho$. The [endpoint kernel expansion](../axis-even/axis.md#2-computing-the-axis-polynomial) gives $q(s,0)$ proportional to

$$
Q(s)=\sum_{j=0}^m w_j P_{N_j}'(s)/\xi_j.
$$

Indeed consecutive coefficients of $P_{N_i}'(0)/(1-bC_i)$ have opposite signs, so taking their difference and normalizing the top term gives the displayed sum. Also

$$
\sum_{j=0}^m \frac{w_j}{\xi_j}(1-a C_j)=\rho(1-a)
\tag{1}
$$

by pairing each $\beta_j$ with $\alpha_{j+1}$ after cancellation of $z-C_j$.

Let $Z_k$ be the real second Legendre solution on $(-1,1)$,

$$
Z_k(s)=P_k(s)\thinspace \mathrm{arctanh}(s)-I_x\frac{P_k(x)-P_k(s)}{x-s}.
$$

See the [localization argument](../axis/interior/corner.md) for its recurrence and Wronskian. Define two real waves

$$
R_j(\phi)=u^{3/2}P_{N_j}'(s)/\xi_j,\qquad
S_j(\phi)=u^{3/2} Z_{N_j}'(s)/\xi_j.
$$

**Lemma 3.** The simultaneous zero conditions are equivalent to

$$
\sum_{j=0}^m w_j R_j=0,\qquad
\sum_{j=0}^m w_j S_j
=\rho(1-a)s/\sqrt u+\kappa s u^{3/2},
\tag{2}
$$

where

$$
\kappa=\frac{2e(1-6b)z}{3d}
\frac{(2n+1)(2n-1)}{n(n-1)}(1-a C_{m-1}).
$$

If $\rho\to R$, then $\kappa\to 8R/(3(1+R)D)$ for either choice of $e$.

**Proof.** The horizontal axis lies in $B_e=0$. For $T_s(p)=\mu_a((p(x)-p(s))/(x-s))$, differentiating the expression for $Z_{N_j}$ and integrating the derivative in $x$ gives

$$
T_s(P_{N_j}')=
(\mathrm{arctanh}(s)+as/u^2)P_{N_j}'(s)-Z_{N_j}'(s)
+s(1-a C_j)/u^2.
$$

The boundary contribution under $I$ is $(s-P_{N_j}(s))/u^2$ because $N_j$ is odd. Thus (1) supplies the first term on the right of the second test at $Q(s)=0$. To compute the change in the test use the [axis formula](../bend/bend.md#1-restoring-one-degree-of-freedom). For $G_j=F_j(b,y)/y$ at odd index,

$$
\mu_b(G_{n+1})=(1-bM)/\xi_m,\qquad
\mu_b(G_3)=-2(1-6b)/3.
$$

Indeed $I(P_{n+1}/y)=-Z_{n+1}(0)=1/\xi_m$ by the Wronskian, and $I(P_n'/y)=1-1/P_n(0)$ by summing the lower odd Legendre terms of $P_n'$, or by $P_n'=yP_{n+1}'-(n+1)P_{n+1}$. Substitute $F_{n+1}=(1-b n(n+1)/2)P_{n+1}+bP_n'$ and subtract $b$. The leading coefficients of $P_j$ are $L_j=2^{-j}\binom{2j}{j}$. Hence

$$
[x^n]Q\cdot\mu_a(x^{n-2}F_{n-2}(a,x))
=\frac{(2n+1)L_n}{\xi_m}\frac{1-a C_{m-1}}{(2n-3)L_{n-2}} .
$$

For the moment identity, the $D_{n-2}=P_{n-1}'$ term reproduces evaluation at 1 and cancels the endpoint subtraction. Inserting the ratio $L_n/L_{n-2}$ shows that $W_e=0$ means precisely $T_s(Q)+\kappa s=0$. Finally $z-C_{m-1}=\delta+2n+1$, so Lemma 2 gives the limit.

## 3. Uniform bounds away from the center

We give the estimates needed even when $s$ approaches 1. Throughout, absolute constants in $O(\cdot)$ can be enlarged for finitely many small $n$.

**Lemma 4.** The coefficients excluding the two pure terms have total mass $O(n^{-1/2})$ and satisfy

$$
\alpha_j\le\frac{K}{n\sqrt{\min(j,m-j)}}\quad(1\le j<m),
\qquad
\beta_j\le\frac{K}{n\sqrt{\min(j+1,m-j)}}\quad(0\le j<m).
\tag{3}
$$

The two waves $Y=R_j,S_j$ satisfy

$$
Y''+\lambda_j^2Y=\frac{3}{4\cos^2\phi}Y,\qquad
(R_j(0),R_j'(0))=(1,0),\quad (S_j(0),S_j'(0))=(0,\eta_j\lambda_j),
$$

where $\eta_j=N_j(N_j+1)/(\lambda_j\xi_j^2)=\pi/2+O(1/(j+1))$. On any closed subinterval of $[0,\pi/2)$ their approximations are

$$
R_j=\cos(\lambda_j\phi)+O(\phi/\lambda_j),\qquad
S_j=\eta_j\sin(\lambda_j\phi)+O(\phi/\lambda_j).
\tag{4}
$$

For $\phi\le1/2$ both errors are also $O(\phi^2)$. For $R_j$ more precisely the error is

$$
\frac{3\phi}{8\lambda_j}\sin(\lambda_j\phi)+O(\phi^4).
\tag{5}
$$

For each fixed $c>0$, when $\lambda_j u\ge c$ both waves and both derivatives divided by $\lambda_j$ are bounded in terms of $c$, and $|R_j|+|S_j|$ is bounded below by a positive constant depending only on $c$. When $\lambda_j u<1$, both waves are $O((\lambda_j u)^{-1/2})$.

**Proof.** Use $l_j\asymp\sqrt{j+1}$ by the central binomial estimate. For the mixed indices the factors in the denominator of $A(j,i)$ are at least $2m(m-j)$ and $2m(m-i)$. Inserting $i=m-j$ and $i=m-1-j$ gives (3). Summing proves the mass estimate.

Differentiate Legendre's equation and change variable to $\phi$. The Wronskian gives $Z_{N_j}(0)=-1/\xi_j$ and parity gives $Z_{N_j}'(0)=0$. This proves the wave equation and the initial data. Stirling's estimate with relative error $O(1/(j+1))$ gives the stated $\eta_j$. Variation of constants adds to the free solution the integral

$$
\int_0^\phi
\frac{\sin(\lambda_j(\phi-v))}{\lambda_j}
\frac{3Y(v)}{4\cos^2 v}\thinspace dv.
$$

The norm of $(Y,Y'/\lambda_j)$ is bounded by its initial norm times $\exp(3\tan\phi/(4\lambda_j))$ by Gronwall's inequality. The determinant of the two scaled columns is the constant $\eta_j$, giving the lower bound. The integral gives (4), and bounding its sine quotient by $\phi-v$ gives the quadratic error. For $R_j$ substitute $Y(v)/\cos^2 v=\cos(\lambda_j v)+O(v^2)$ to get (5).

For the last estimate put $h=\pi/2-\phi$ and start at $h_0=1/\lambda_j$. The preceding bounds give $|Y(h_0)|+h_0|Y'(h_0)|=O(1)$ in this variable. The equation becomes

$$
Y''-\frac{3}{4h^2}Y=\left(\frac{3}{4\sin^2 h}-\frac{3}{4h^2}-\lambda_j^2\right)Y .
$$

The coefficient on the right is $O(\lambda_j^2)$. The homogeneous powers are $h^{-1/2},h^{3/2}$. For $0<h\le v\le h_0$ the integral kernel has magnitude at most $h^{-1/2}v^{3/2}$, by their Wronskian. Thus $\sqrt h |Y(h)|$ is bounded by $O(\sqrt{h_0})$ plus the integral of $K\lambda_j^2 v\sqrt v |Y(v)|$ from $h$ to $h_0$. The integral of $K\lambda_j^2v$ is bounded, so Gronwall gives the assertion. When $h\ge h_0$ the preceding bound for fixed $c$ suffices.

**Lemma 5.** Along any sequence satisfying (2) with $n\to\infty$ we have $\phi\to0$, $\rho\to1$, $\sin(\lambda_m\phi)\to0$ and $\cos(\lambda_m\phi)\to-1$.

**Proof.** Pass to a subsequence with $\phi$ and $\rho$ converging. At a root we must have $nu\ge c_0$ for an absolute $c_0>0$. Indeed $|P_{N_j}'|\le C_j$ on the interval by the derivative expansion. Markov's inequality then gives $|P_{N_j}''|\le n^2 C_j$. If $n^2 u^2<1/2$, every $P_{N_j}'(s)$ is positive. In the original reproducer sum $\sum_{j=0}^m\Delta U_j(a,s) U_{m-j}(b,0)$ the second factors alternate, so derivative positivity alone would not suffice. Instead, in $Q$ the normalized absolute contribution of all terms other than the top is at most

$$
\frac{\rho C_0}{l_0}+
\sum_{j<m}(w_j-\rho\mathbf1_{j=0})\frac{C_j}{l_j}
=O(1+n)
$$

by (3), whereas the top term has magnitude at least $C_m/(2l_m)\asymp n^{3/2}$. This proves the assertion for large $n$.

For $nu\ge c_0$, the mixed contributions to both equations in (2) are $o(1)$. For $\lambda_j u\ge1$ use the mass estimate. For the other indices use the last estimate of Lemma 4. On $j\le m/2$ it costs at most $K\sum_{j\le m/2}1/(\sqrt n(j+1))$ by (3). For $j>m/2$ use the bound for fixed $c$.

The pure term at index zero is explicit:

$$
R_0=u^{3/2},\qquad S_0=u^{3/2}\thinspace \mathrm{arctanh}(s)+s/\sqrt u.
$$

The singular term in $S_0$ cancels the term on the right of (2) up to $O(a/\sqrt u)=o(1)$. If $u\to0$, (2) then forces both top waves to vanish in the limit, contrary to Lemma 4.

If $\phi$ tends to an interior angle, let $s_0,u_0$ denote the limiting sine and cosine and $\kappa_0$ the limit in Lemma 3. By (4) and the identity for the sum of the squared sine and cosine we would have

$$
1=R^2u_0^3+\frac4{\pi^2}u_0^3
\bigl(\kappa_0 s_0-R\thinspace \mathrm{arctanh}(s_0)\bigr)^2.
$$

Here $0\le\kappa_0\le R$ since $D>8/3$. Also $\mathrm{arctanh}(s_0)\le s_0/u_0$ by differentiation. Thus the right side is at most $u_0^3+(4/\pi^2)u_0 s_0^2<1$. Only $\phi\to0$ remains. Equations (2) and (4) now give the three other limits. In particular $\phi\ge c_1/n$ eventually for some $c_1>0$.

## 4. Pairing the middle coefficients

Suppose for contradiction that (2) holds along the sequence of Lemma 5. In particular $\delta,d\to2D$. Take an odd multiple $c$ of $\pi$ with

$$
\lambda_m\phi=c+\epsilon,\qquad \epsilon\to0.
$$

The multiple can vary with $n$. Put

$$
H_1=\sum_{j=1}^{m-1}\alpha_j\sin(\lambda_j\phi),\qquad
H_2=\sum_{j=0}^{m-1}\beta_j\sin(\lambda_j\phi),\qquad H=H_1+H_2.
$$

Let $K_1,K_2$ denote the same sums with cosines.

**Lemma 6.** Along this sequence,

$$
H_1-H_2=o(|\epsilon|+\phi),\qquad H\ge-o(|\epsilon|+\phi).
\tag{6}
$$

Further,

$$
K_1+K_2=
-\tan((\epsilon+3\phi/2)/2)H_1
-\tan((\epsilon-\phi/2)/2)H_2
+o(1-\rho).
\tag{7}
$$

Here the last error is zero when $\rho=1$.

**Proof.** Replace $z-tC_i$ by $z-C_i$ in the mixed coefficients only. This makes each group symmetric under its own reflection. The relative change is at most

$$
\frac{(1-t)C_i}{z-C_i}\le K(1-\rho)/n
$$

because $i<m$ and $(1-t)M=O(1-\rho)$ by the exact formula in Section 1 and bounded $d$. The total absolute change is $O((1-\rho)n^{-3/2})$ by (3), also $o(\phi)$. In the first symmetric group the paired angles add to $c+\epsilon+3\phi/2$, in the second to $c+\epsilon-\phi/2$. Summing cosines and sines about each midpoint proves (7), including unpaired midpoint terms.

For the sine sums, replace the upper half by the reflected lower half. The difference of paired sines is $O(|\epsilon|+\phi)$, so the total error is $O(n^{-1/2}(|\epsilon|+\phi))$. A midpoint term costs $O(n^{-3/2})$ by (3). We may use $1\le j\le\lfloor m/2\rfloor$ for both lower halves with the same order of error. The extra $\beta_0$ at the lower end contributes $O(\phi/n)$.

For either symmetric lower half let $h=j/m$ and set

$$
g_j=\frac{\delta(z-t)}{l_m}\frac{1}{\pi m^3}
\frac{1}{(1+h)(2-h)\sqrt{h(1-h)}} .
$$

Both coefficients equal $g_j(1+O(1/j))$ uniformly there. Indeed $l_j=2\sqrt{j/\pi}(1+O(1/j))$ and $l_i=2\sqrt{(m-j)/\pi}(1+O(1/m))$ for $i=m-j,m-1-j$. Also $z-C_j=2m^2(1-h^2)(1+O(1/m))$, and $z-C_i=2m^2 h(2-h)(1+O(1/j))$. As $|\sin(\lambda_j\phi)|\le K j\phi$, the replacement costs $O(\phi\sum g_j)=O(\phi/\sqrt n)$. Replacing each sine by $\sin(2j\phi)$ costs the same.

Thus each of $H_1,H_2$ equals $2\sum_{j=1}^{\lfloor m/2\rfloor}g_j\sin(2j\phi)$ up to $o(|\epsilon|+\phi)$. The positive $g_j$ decrease on this half because $(1+h)(2-h)=2+h(1-h)$. Every initial sum of the sines is at least $-(1-\cos\phi)/(2\sin\phi)$ by the geometric series. Summation by parts bounds the weighted sum below by $-O(\phi g_1)$. This proves (6).

## 5. Excluding the last possible cancellation

**Proof of Theorem 1.** In the second equation of (2) subtract the term $\rho S_0$. On all the remaining terms we can replace $S_j$ by $(\pi/2)\sin(\lambda_j\phi)$ with total error $o(\phi)$. Indeed for each mixed term (4) and $|\sin(\lambda_j\phi)|\le\lambda_j\phi$ give an error $O(\phi)$ before applying (3). For the top term use (4) and $O(|\epsilon|/n)=o(\phi)$. Thus

$$
-\sin\epsilon+H=-g\phi+o(\phi),\qquad
g=\frac2\pi\left(1-\frac4{3D}\right),\qquad 0<g<\frac12 .
\tag{8}
$$

For example $2.78<D<2.80$ follows from $0.693<\log 2<0.694$ by the series for $2\thinspace \mathrm{arctanh}(1/3)$. The strict upper bound on $g$ is essential. With the original auxiliary polynomial the value would be $2/\pi$.

Since $H=O(n^{-1/2})$, we have $\epsilon=O(n^{-1/2}+\phi)$. Consequently $\epsilon^3=o(\phi)$, and (8) gives

$$
\epsilon=H+g\phi+o(\phi).
\tag{9}
$$

In particular $|\epsilon|+\phi$ and $|H|+\phi$ are comparable. By (6) the negative part of $H$ is $o(\phi)$.

Now use the first equation of (2). For the pure constant term use $R_0=1-3\phi^2/4+O(\phi^4)$. For the top term the error in (5) is $O(\phi|\epsilon|/n+\phi^4)=o(\phi^2)$. By Lemma 4 the mixed error is $O(\phi^2/\sqrt n)$. We obtain

$$
0=-(1-\rho)+\frac{\epsilon^2}{2}-\frac34\phi^2+K_1+K_2+
o(\phi(|H|+\phi)).
$$

Here $\epsilon^4=o(\phi(|H|+\phi))$ by (9) and $\epsilon^3=o(\phi)$. In (7) the cubic errors are $o(\phi(|H|+\phi))$, since (6) bounds both $H_i$ by $O(|H|+\phi)$. Using (6) again for the linear terms gives

$$
K_1+K_2=-\frac{\epsilon H}{2}-\frac{\phi H}{4}
+o(\phi(|H|+\phi))+o(1-\rho).
$$

The large terms cancel by (9). What remains is

$$
0=-(1-\rho)+\left(\frac g2-\frac14\right)\phi H+
\left(\frac{g^2}{2}-\frac34\right)\phi^2
+o\bigl(1-\rho+\phi(|H|+\phi)\bigr).
$$

Both coefficients are strictly negative, and the negative part of $H$ contributes only $o(\phi^2)$. The right side must be strictly negative for large $n$, a contradiction. This proves the stated uniform exclusion.
