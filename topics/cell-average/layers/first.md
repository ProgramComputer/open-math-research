# The first extension layer at odd half degree and equal weights

This result concerns the [odd isotropic criterion](../central/criterion.md) and [degree recurrence](layers.md) for [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). It treats every odd half degree at equal directional weights. The later layers, and the unequal-weight cases, remain open in this approach. No formal verification.

**Theorem 1.** In the setting of the odd isotropic criterion with $n=2m-1\ge3$, the quotient product form is positive definite through degree $n+1$. Equivalently, the first new layer in the degree recurrence passes for every such $n$.

The new moments of degree $2n+2$ form a Hankel correction to a product rule. Exchange of the coordinates turns it into a Toeplitz matrix, with opposite signs in the two exchange symmetries. We prove positivity of the Toeplitz matrix on the symmetric part by trigonometric interpolation. For the antisymmetric part we prove a strict ordering of its diagonals. The known null vector then gives a weighted sum of squares. The only polynomial checks in the proof have fixed size, independent of $m$.

## 1. The first new moments

Use coordinates $x,y$ equal to twice the original ones, so the endpoints are $\pm2$. Let $I,E$ be normalized integration and endpoint averaging on this interval. Write $C_i=(i+1)(i+2)/2$ for $i\ge-2$, $z=C_n+\delta$ for the maximum boundary-to-area ratio on squares, $H_i=z-C_i$ and $L_i=4^{-i}\binom{2i}{i}$. The residual is

$$
L=\mu\otimes\mu-z^{-2}E\otimes E,\qquad \mu=I-E/z .
$$

Use monic orthogonal polynomials $p_i$ for $\mu$ through $n+1$. For the last polynomial only orthogonality to the lower degrees is required. Its monic normalization uses $H_{n-1}>0$. The endpoint and norm formulas in the degree recurrence give

$$
Q_i=p_i(2)=\frac{z}{L_iH_{i-2}},\qquad
D_i=\mu(p_i^2)=\frac{H_i}{(2i+1)L_i^2 H_{i-2}},\qquad
G_i=\frac{Q_i}{D_i}=\frac{(2i+1)L_i z}{H_i}.
$$

Here $Q_i$ is used to $n+1$ and the other two formulas to $n$. Change the moment of $\mu$ in degree $2n+2$ to make $D_{n+1}=0$. This is possible since $p_{n+1}$ is monic. It leaves the displayed endpoint values and all lower moments unchanged. Denote this auxiliary extension by $\widetilde\mu$ and the associated residual by $\widetilde L$.

The unscaled corner reproducer in the odd isotropic criterion is

$$
q=\sum_{i+j\le n,\ i\ \mathrm{odd},\ j\ \mathrm{even}}
G_iG_j p_i(x)p_j(y).
$$

It satisfies $q(2,2)=z^2$. Write $q^\ast(x,y)=q(y,x)$ and $T$ for the quotient functional on $\mathbb R[x,y]/(q,q^\ast)$ from that criterion. The quotient is invariant under exchange and both coordinate reflections, and the leading forms are coprime. Through degree $2n$ the functional is $L$. We always use $T$ for the higher moments.

For $0\le s\le n$ put

$$
F_s=\frac{G_sG_{n-s}}{G_0G_n},\qquad
V_s=\frac{Q_{s+1}Q_{n-s+1}}{G_0G_n}.
$$

These two sequences are symmetric about $n/2$. Put $d=m-1$, $f_i=F_{2i}$ and $v_i=V_{2i}$ for $0\le i\le d$. Also set $f_m=0$ and $v_m=v_0$. In particular $f_0=1$. For $0\le j\le m$ put

$$
t_j=(T-\widetilde L)(x^{2m+2j} y^{2m-2j}),\qquad
M_r=(t_{|i-j|})_{0\le i,j\le r}.
$$

**Lemma 2.** For $r=d,m$ one has

$$
M_r(f_i)_{i=0}^r=(v_i)_{i=0}^r.
\tag{1}
$$

For $0\le j<m$ test $q$ against $p_{2j+1}(x)p_{2m-2j}(y)$. Their product is killed by $T$. The product part of $\widetilde L$ vanishes by orthogonality since the multiplier has total index $n+2$. The corner part is $-Q_{2j+1}Q_{2m-2j}$. Only the top homogeneous parts contribute to the difference, since all lower degrees have even total degree at most $2n$. The term of $q$ with first index $n-2i$ therefore contributes $G_0G_n f_i t_{|j-i|}$, using exchange. For $j=m$ use $xp_{2m}(x)$ instead. The product part vanishes because $p_{2m}$ is orthogonal to all degrees through $2m$ under $\widetilde\mu$, including itself. The endpoint product $2Q_{2m}$ is the same as at $j=0$. This proves (1).

Order the new monomials by first index $p+2i$, with $p=0,1$. The second index is $2m-p-2i$. Put $r=m-p$ and let $J_r$ reverse the $r+1$ entries. In either parity the Gram matrix of the layer after orthogonal subtraction of lower degrees is

$$
\mathcal H= D+M_rJ_r-\gamma aa^{\mathsf T},\qquad
D_{ii}=D_{p+2i}D_{2m-p-2i},\quad a_i=Q_{p+2i}Q_{2m-p-2i}
\tag{2}
$$

for some $\gamma>0$. Indeed in the monic product basis the auxiliary product pairing is diagonal. The difference $T-\widetilde L$ affects just this top block and contributes $t_{|i+j-r|}$. Eliminating the lower degrees from the negative rank-one corner correction retains exactly that direction $a$ with negative sign. The lower Gram is strictly positive since this parity uses only lower degrees through $n-1$. Explicitly $\gamma=1/(z^2-\sum G_i Q_i G_j Q_j)$, summing over those lower indices of the given coordinate parities.

Both $f$ and $J_r f$ lie in the kernel of (2). They are the leading vectors of the two appropriate multiples of $q,q^\ast$ by $x,y$, divided by $G_0G_n$. These independent vectors are the only new leading relations by coprimality. We must prove positivity modulo their span.

## 2. Two sequences of geometric moments

**Lemma 3.** Each of $F_s$ and $V_s$ has a representation

$$
A_s=\int_0^1 (t^s+t^{n-s})\thinspace d\eta(t),\qquad 0\le s\le n,
\tag{3}
$$

with a finite positive nonzero measure supported in $(0,1)$, possibly different for the two sequences.

Put $z=(n+e+1)(n+e+2)/2$. We have $0<e<1/2$. For $m\ge3$ this follows from $\delta<31/10$ proved below, since $\delta=(n+3/2)e+e^2/2$. For $m=2$ the spectral sum at $\delta=3/2$ is less than 1 by substitution.

We exhibit a sequence of ordinary moments $B_s$ such that $A_s$ is a positive constant times $B_s B_{n-s}$. Factoring $H_s$ and using the half-integer gamma formulas gives the following choices.

$$
\begin{array}{c|c}
A & B_s \\
\hline
F & \displaystyle
\frac{\Gamma(s+3/2)}{\Gamma(s+2)}
\left(1+\frac{1-e}{s+e}\right)\frac1{n+e+s+3}\\
V & \displaystyle
\frac{\Gamma(s+2)}{\Gamma(s+5/2)}
\left(1+\frac{1/2-e}{s+1+e}\right)\frac1{n+e+s+2}
\end{array}
$$

Each gamma ratio is a positive moment sequence by the beta integral. Each reciprocal of $s+c$, $c>0$, is one by integrating $t^{s+c-1}$. Sums and products preserve the property, using multiplication of the integration variables for products. Each $B_s$ therefore comes from a measure with no endpoint atoms and no interior atoms. Split the double integral for $B_sB_{n-s}$ by the order of its two variables and use their ratio $t$ as the new variable, absorbing the larger variable raised to $n$ into the measure. This proves (3).

In particular $F_s,V_s$ decrease strictly up to $s=m-1$, as follows by subtracting consecutive terms in (3).

## 3. Positivity by interpolation

**Lemma 4.** Suppose two sequences satisfy (3) with $n=2d+1$, $d\ge1$. Define $f,v,M_r$ as above with $f_0=1$. Then (1) implies $M_d>0$ and $M_m$ is positive definite on the symmetric vectors.

We first construct $d+1$ angles for testing (1). Write $f(z)=\sum_{i=0}^d f_i z^i$, using $z$ as a polynomial variable only in this section. On $z=e^{i\theta}$ put $g(z)=z^d f(1/z)$. For the geometric sequence $f_i=t^{2i}+t^{2d+1-2i}$ the finite geometric sums give

$$
g(z)=z^d(A-Bz)+C-D/z,
$$

where

$$
(A,B,C,D)=\frac{(1+t^{2d+5},\ t^2+t^{2d+3},\ t+t^{2d+4},\ t^3+t^{2d+2})}{|1-t^2 z|^2}.
$$

Use the same notation for the integrals of these entries against the measure for $F$. At $0<\theta\le\pi$ they are finite. We have $B>D$, $A-B>C-D>0$, so $|A-Bz|>|C-D/z|$. At $z=1$ all coefficients of $g$ are positive. Thus $g$ has no unit-circle zero. This remains true on the straight homotopy to $z^d$ since that monomial has just $A=1$. Hence all its roots lie in the open unit disk. Its argument increases strictly with $\theta$, because each factor $z-\alpha$ contributes derivative $\Re(z/(z-\alpha))>0$. By reality and winding number the increase from 0 to $\pi$ is $d\pi$. There are exactly $d+1$ points $0=\theta_0<\dots<\theta_d=\pi$ where $R=g(z)$ is real. Its sign is $(-1)^j$ at $\theta_j$.

At these points we need the lower bound

$$
R\ge-K,\qquad K=\int_0^1\frac{1+t^{2d+2}}{1+t}\thinspace d\eta_F(t).
\tag{4}
$$

It suffices to check $0<\theta\le\pi$. Write $c=\cos\theta$ and $u=1-c$. We have $A-B\ge2(B-D)$, since before integration this says $(1+t)(1-t^{2d+3})\ge2(t^2-t^{2d+2})$. Moreover

$$
K+C-Dc=A-Bc+u X,\qquad
X=\int_0^1\frac{(1+t^2)(t^2+t^{2d+2})}{(1+t)|1-t^2z|^2}\thinspace d\eta_F(t)\ge\frac{B+D}2.
$$

Thus $2u(A-Bc)X\ge (B^2-D^2)\sin^2\theta$. After squaring this gives $|K+C-D/z|\ge|A-Bz|$. Since $|R-C+D/z|=|A-Bz|$ and $C-Dc>0$, a real $R<-K$ is impossible.

Let $T_i,U_i$ be the Chebyshev polynomials of the first and second kinds. Define a functional $\Phi$ by $\Phi(T_{d-i})=v_i$. The polynomial

$$
P(x)=(x^2-1)\sum_{i=0}^{d-1} f_i U_{d-i-1}(x)
$$

has positive leading coefficient and its roots are precisely $c_j=\cos\theta_j$, since the inner sum gives $\Im g(e^{i\theta})/\sin\theta$ away from the endpoints. Therefore $P'(c_j)$ has sign $(-1)^j$. We prove

$$
\Phi\big(P(x)/(x-c_j)\big)>0.
\tag{5}
$$

By (3) take $v_i=s^{2i}+s^{2d+1-2i}$ with $0<s<1$ and put $r=s^2$. At $c=c_j$, $z=e^{i\theta_j}$, the left side of (5) equals

$$
\frac{1-r^2}{|1-rz|^2}
\left[f(r)-s r^d f(1/r)+(s-r^d)R\right].
\tag{6}
$$

For the calculation use the divided difference of $B_k(x)=(x^2-1)U_{k-1}(x)$, $k\ge1$,

$$
\frac{B_k(x)-B_k(c)}{x-c}
=T_k(x)+T_k(c)+2\sum_{h=1}^{k-1} T_{k-h}(x) T_h(c).
$$

This follows from the cosine recurrence. The term $v_i=r^i$ uses

$$
1+2\sum_{h=1}^{k-1}r^h\cos(h\theta)+r^k\cos(k\theta)
=\frac{(1-r^2)(1-r^k\cos(k\theta))+2r^{k+1}\sin\theta\sin(k\theta)}{|1-rz|^2}.
$$

With $k=d-i$ the sine terms sum to zero by $\Im g(z)=0$. Adding the reversed contribution with multiplier $s$ gives (6).

Use (4) since $s\ge r^d$. It remains to show for each geometric sequence for $f$ that

$$
f(s^2)-s^{2d+1} f(s^{-2})>
(s-s^{2d})\frac{1+t^{2d+2}}{1+t}.
$$

Put $S=s^{2d+2}$ and $T=t^{2d+2}$. The left side is $(1-ST)/(1+st)+(T-S)/(s+t)$. Multiply the difference by $(1+t)(1+st)(s+t)$ and divide by $1-s$. The result is

$$
(s+t)(st+t+1)+T(1+st)(s+t+1)
+\frac{S}{s^2}(1+st)(st+s+t)+\frac{ST}{s^2}(s+t)(st+s+1)>0.
$$

This proves (5).

By interpolation $\Phi$ is a sum of evaluations at $c_j$ with coefficients of sign $(-1)^j$. Divide each coefficient by $R_j=g(e^{i\theta_j})$ to get positive numbers $\rho_j$. Then

$$
v_i=\sum_{j=0}^d\rho_j R_j \cos((d-i)\theta_j)
=\sum_{a=0}^d f_a\sum_{j=0}^d\rho_j\cos((i-a)\theta_j).
$$

Hence $t_k=\sum_j\rho_j\cos(k\theta_j)$ for $0\le k\le d$. For uniqueness, any $t_0,\dots,t_d$ have such a representation with signed weights by invertibility of the cosine evaluation matrix. The resulting $v_i$ determine the weights by the same matrix and the nonzero $R_j$. Consequently $M_d$ is positive definite. Its form is the sum of $\rho_j|\sum_a u_a e^{ia\theta_j}|^2$, and a polynomial of degree at most $d$ cannot vanish at all $d+1$ points unless it is zero.

Extending the same cosine representation to $t_m$ would give $v_{d-1}$ in the last equation of (1), since $m=d+1$. Instead that equation gives $v_0\ge v_{d-1}$ by (3). Hence $t_m$ increases by exactly $v_0-v_{d-1}\ge0$ because $f_0=1$. Increasing the two opposite corner entries adds a nonnegative form on the symmetric vectors. The unmodified form there was already positive definite. Indeed a real polynomial of degree at most $d+1$ vanishing at the nodes also vanishes at their conjugates, giving $2d$ distinct points. For $d\ge2$ this exceeds $d+1$. For $d=1$ the only possible multiple of $z^2-1$ with symmetric coefficients is zero. This proves Lemma 4.

## 4. The order of the Toeplitz entries

Define $s_{2i}=t_i$ and $s_{2i+1}=t_{m-1-i}$ for $0\le i\le m-1$. This interleaves the two ends of the Toeplitz sequence, omitting $t_m$, and gives $s_{n-i}=s_i$. Write

$$
a_i=s_i-s_{i+1},\qquad g_i=F_i-F_{i+1},\qquad
b_i=V_i-V_{i+1},\qquad 0\le i\le m-2.
$$

We know $g_i,b_i>0$ by (3). For $0\le i,j\le m-2$ define $N_{ij}a=s_{|i-j|}-s_{i+j+1}$. This is a nonnegative linear combination of the entries of $a$, because by symmetry it equals

$$
\sum_{h=|i-j|}^{\min(i+j,2m-3-i-j)} a_h .
$$

Define $N_{ij}b$ similarly with $V$ in place of $s$.

**Lemma 5.** All $a_i$ are strictly positive.

To prove it, subtract paired entries in (1) under reversal. At even indices $i=2h$ subtract entry $d-h$ from entry $h$ in (1) for $r=d$. At odd indices $i=2h-1$ subtract entry $h$ from entry $m-h$ in (1) for $r=m$. For instance, the odd subtraction gives

$$
v_{m-h}-v_h=t_{m-h}-t_h+
\sum_{1\le l<m/2}g_{2l-1}(t_{|h-l|}-t_{m-h-l}).
$$

The endpoint difference on the right is $a_{2h-1}$. The middle entry for even $m$ cancels. The resulting system is

$$
b_i=\lambda_i a_i+
\sum_{1\le j\le m-2,\ j\equiv i\bmod2}g_j N_{ij}a,
\qquad
\lambda_i=\begin{cases}g_0&i\ \mathrm{even},\\
1&i\ \mathrm{odd}.\end{cases}
\tag{7}
$$

For example the paired coefficients in the larger matrix are $f_{m-h}-f_h=F_{2h-1}-F_{2h}$ for $1\le h<m/2$ and $f_0-f_m=1$ at the endpoints. In the smaller matrix they are $f_h-f_{d-h}=F_{2h}-F_{2h+1}$.

We claim for fixed $j$ that

$$
\frac{N_{ij}b}{b_i}\le\frac{N_{jj}b}{b_j}
=\frac{V_0-V_{2j+1}}{V_j-V_{j+1}}.
\tag{8}
$$

For $i<j$ the numerator increases with $i$ and the denominator decreases. For the numerator this follows from (3), where the integrand is $(t^{j-i}-t^{n-1-j-i})(1-t^{2i+1})$. For $i\ge j$ the ratio is the average of $\sum_{k=-j}^j t^k$ against the positive weight $(1-t)(t^i-t^{n-1-i})\thinspace d\eta_V(t)$. The function being averaged decreases with $t$. Compared to the weight at $i=j$, the new density is multiplied by the increasing ratio

$$
\frac{\sinh((m-1-i)x)}{\sinh((m-1-j)x)},\qquad x=-\log t.
$$

Indeed $x\coth x$ increases for $x>0$. Pairing the two cross terms in the double integral of the difference of averages proves (8).

The scalar estimate of Section 6 will show that in each parity

$$
\sum_{1\le j\le m-2,\ j\equiv i\bmod2}
\frac{g_j}{g_0}\frac{V_0-V_{2j+1}}{V_j-V_{j+1}}<1.
\tag{9}
$$

Write (7) as $(I+B)a=c$, with $c_i=b_i/\lambda_i$ and $B$ entrywise nonnegative. Since $g_0\le\lambda_i\le1$, (8) and (9) give $Bc<c$ entrywise. Thus $B$ has norm less than one in the maximum norm weighted by $c_i$. Consequently $a=\sum_{k\ge0} B^{2k}(c-Bc)>0$. This proves Lemma 5.

## 5. Conclusion of the layer proof

The two exchange symmetries in (2) are orthogonal. On the symmetric space $D+M_r$ is positive definite by Lemma 4. Subtracting a rank-one form leaves a nonzero null vector $f+J_rf$. Thus this block is positive semidefinite with precisely that null direction.

On the antisymmetric space (2) reduces to $D-M_r$ since the vector of endpoint products is symmetric. In coordinates paired under reversal, the entries of $M_r$ are

$$
t_{|i-j|}-t_{r-i-j},\qquad 0\le i,j<r/2 .
$$

For $r=d$ these are $N_{2i,2j}a>0$. For $r=m$ and $i,j>0$ they are $N_{2i-1,2j-1}a>0$. When $r=m$, $i=0<j$ the entry is $-a_{2j-1}<0$. The antisymmetric null vector $f-J_rf$ has paired entries $g_{2i}>0$ for $r=d$. For $r=m$ its first entry is 1 and every other paired entry is $-g_{2i-1}<0$. Thus conjugating the paired matrix of $D-M_r$ by the diagonal of its null vector gives a symmetric matrix with zero row sums and strictly negative off-diagonal entries. Its quadratic form is a sum of squares of pairwise differences with positive coefficients, so its only null direction is the constant vector. This also holds in dimension one. Consequently (2) is positive definite modulo its two stated null directions in each parity, proving Theorem 1 subject to (9).

## 6. Uniform scalar estimates

This section proves (9) using a rational upper bound whose sum in each parity is less than one. Its verification only uses the signs of fixed integer polynomial coefficients. With Python 3 and SymPy installed and assertions enabled, run `python3 first_checks.py`. The expected output has a spectral line with 692 positive coefficients, a check of the terms of positive shift degree, and three region lines with 851, 861 and 816 positive coefficients respectively.

### 6.1 The spectral estimate

We use the spectral sum of the odd isotropic criterion and prove $\delta<31/10$. Put $p=31$, $q_0=10$, $Z=m(2m+1)q_0+p$, and

$$
D=p((4m-1)q_0+p)(Z-q_0),\qquad
E=D-(4m-1)Zq_0^2.
$$

At the trial $z=Z/q_0$, $E/D$ is one minus the final term of that spectral sum. It is positive by expansion at $m=2$. For $1\le i<m$ and $j=m-i$, the other terms divided by $E/D$ equal $P/Q$, where

$$
P=D(4i-1)Z(j+1)(2j+1)q_0^2,
$$

$$
Q=E(Z-q_0 i(2i+1))(Z-q_0(i-1)(2i-1))(Z-q_0(j+1)(2j+1)).
$$

To bound their sum, use a rational function of $a+b=m-1$ with values 0 and 1 at the two ends. Its first differences are chosen to dominate the individual terms. Put

$$
\begin{aligned}
C(a,b)&=(2a+2)(2b+3),\\
S(a,b)&=3691-608464b+559272a-151951b^2+41687ab+56927a^2\\
&\quad+65159b^3+37816ab^2+43375a^2b-9410a^3\\
&\quad+253b^4+22119ab^3+25027a^2b^2+7016a^3b-214a^4,\\
H(a,b)&=\frac{a}{m-1}+\frac{ab S(a,b)}{10000(m-1)^4 C(a,b)}.
\end{aligned}
$$

Then $H(i,j-1)-H(i-1,j)>P/Q$. Indeed multiply the difference by $10000(m-1)^4 Q C(i,j-1)C(i-1,j)m^{20}$ and put $i=x+1$, $j=y+1$. The resulting polynomial has nonnegative coefficients and positive constant. This is the check `spectral`. Summation telescopes to one, so the original spectral sum is less than one. Its strict decrease proves the desired estimate.

### 6.2 The bound per index

Assume $m\ge3$, as the two sums in (9) are empty otherwise. For $1\le v\le m-2$ write $k=m-v$. We claim

$$
m\frac{g_v}{g_0}\frac{V_0-V_{2v+1}}{V_v-V_{v+1}}
< 2+\frac5{3v}-\frac5{3k}-\frac1{3(m+5)} .
\tag{10}
$$

Here are details of the polynomial verification. We use

$$
L_i^2\le \frac1{\pi(i+1/4)}\quad(i\ge0),\qquad
L_i^2\ge \frac1{\pi(i+17/64)}\quad(i\ge4).
$$

In fact $(i+c)L_i^2$ tends to $1/\pi$ by Wallis's limit. The difference between consecutive terms has the sign of $(1-4c)i+1-3c$. All lower bounds below have indices at least $n\ge5$. Put $p=157/50<\pi$, $a=v$ and $b=n-v$. From the endpoint and norm formulas define

$$
\begin{aligned}
f&=\frac{F_{v+1}}{F_v}=\frac{(2a+3)2b H_a H_b}{(2a+2)(2b+1)H_{a+1}H_{b-1}},\\
h&=\frac{V_{v+1}}{V_v}=\frac{(2a+4)(2b+1)H_{a-1}H_{b-1}}{(2a+3)(2b+2)H_a H_{b-2}},\\
f_1'&=F_1=\frac{3n H_0 H_n}{(2n+1)H_1H_{n-1}},\\
R_i&=\frac{(2i+1)^2 H_{i-1}}{(2i+2)(i+1/4)H_i}.
\end{aligned}
$$

Then

$$
m\frac{V_0}{g_0}\frac{g_v}{b_v}
\le \frac{4m(n+1)(n+17/64)H_0 H_n}{p(2n+1)^2 z H_{n-1}(1-f_1')}
R_a R_b\frac{1-f}{1-h}=:A/B.
$$

Indeed $G_i/Q_{i+1}=(2i+1)L_iL_{i+1}H_{i-1}/H_i$ and $V_0=4(n+1)H_0H_n/((2n+1)^2 L_n^2 z H_{n-1})$. For the factor still to subtract,

$$
\left(\frac{V_{2v+1}}{V_0}\right)^2\ge
\frac{z^2 H_{n-1}^2}{4H_{2v}^2H_{n-2v-2}^2}
\frac{p(2v+2+1/4)(n-2v+1/4)}{n+1+17/64}=:L'/M'.
$$

This follows by applying the same bounds to $L_{n+1}/(L_{2v+2}L_{n-2v})$. To keep the check rational use $\sqrt w\ge 2r w/(w+r^2)$ with $w=L'/M'$ and $r=48/100$. Thus it remains to check

$$
\frac AB\left(1-\frac{2r L'}{L'+r^2 M'}\right)
<2+\frac5{3v}-\frac5{3k}-\frac1{3(m+5)}.
$$

The function `folding` clears positive denominators in the right side minus the left. It substitutes $v=1+x$, $k=2+y$, $\delta=(31+10u)/(10+10u)$, which covers $1<\delta\le31/10$. The lower bound $\delta\ge1$ follows by testing the univariate optimal square and equality is covered by continuity of the bound, or excluded by strict improvement from another entry of the irreducible square block. In detail $P_{n+1}'(x/2)$ has a nonzero first Legendre coefficient, so the second boundary form couples it nontrivially to $P_1(x/2)P_2(y/2)$, orthogonal to it for area integration. The code uses $z$ and $H_i$ multiplied by the common factor $10+10u$ and the ratios are unchanged.

All terms with positive degree in $u$ have nonnegative coefficients. The constant term in $u$ has nonnegative coefficients with a strictly positive constant after replacing $(x,y)$ by $(X+Y,Y)$, $(X+Y,2X+Y)$ or $(X,2X+Y)$, with $X,Y\ge0$. The three substitutions cover $0\le y\le x$, $x\le y\le 2x$, and $y\ge 2x$, respectively. This proves (10).

### 6.3 Summation

For even $m$, in each parity there are $m/2-1$ terms. The sum of $1/v-1/(m-v)$ is less than one by cancellation, so the sum of the right sides of (10) is less than $m$. For odd $m$ and even $v$ there are $(m-3)/2$ terms and the same reciprocal sum is less than one by pairing $1/(2j)$ with $1/(2j+1)$.

For odd $m$ and odd $v$ there are $(m-1)/2$ terms. The reciprocal sum is the alternating harmonic sum through $m-1$, less than $347/500-1/(2m)$ because $\log 2<347/500$ and the remainder is $\int_0^1 x^{m-1}/(1+x)\thinspace dx\ge1/(2m)$. The required comparison reduces to

$$
1+\frac{m-1}{6(m+5)}-\frac53\left(\frac{347}{500}-\frac1{2m}\right)
=\frac1{100}+\frac5{6m}-\frac1{m+5}>0.
$$

The numerator after multiplication by $300m(m+5)$ is $3m^2-35m+1250>0$. Thus both parity sums in (9) are strictly less than one. This completes the proof.
