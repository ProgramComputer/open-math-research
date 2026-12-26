# A projection on the full square and a finite test in three angles

A finite range of the ordinary total-degree cases of [Cui, Ding and Wu, arXiv:2212.05045v1, Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20) at odd half degree, [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). ProgramComputer with OpenAI Codex. The [independent agent-assisted review](review.md) identified a gap in the initial weight coverage. We now check a second interval down to zero. No Lean or Rocq verification.

Write $n=2m-1$, $N=2m$, $M=m(2m+1)$ and $k=2n$ or $2n+1$. **Partial theorem.** For $17\le m\le128$ and every $-1\le\theta\le1$, a square attains the optimum on the ordinary total-degree space, subject to the stated arithmetic assumptions. The method is designed for finite ranges. The current cost summed through order $m$ grows approximately as $m^4$.

The geometric test changes two features of the [exchange calculation](../exchange.md). We keep the original order of the axes. We also project without tilting either terminal row. The uncorrected determinant can then have a large negative value near $y=1$. We subtract a multiple of the second node equation, computed from the entire first projected row at that edge. A small derivative term retains a positive margin close to $x=1$.

Two computational changes reduce the cost. A logarithmic coordinate for the weight places the spectral root on a holomorphic branch in a strip of fixed width. Only an explicit Fourier tail is needed in this third variable. In all three variables we use second and fourth differences of the sampled values. This allows a coarser grid than a bound from just the maximum and minimum samples. Both determinant sums are evaluated with running sums. The arithmetic errors of the running sums are bounded by one positive calculation per weight.

## 1. The polynomial on the square

Use Sections 1–4 of [the exchange calculation](../exchange.md), always in the original order, and take $\tau_x=\tau_y=0$. We use $N=2m$ in place of that note's letter for $B_{m-1}$. The fixed-point projection formulas remain valid, since their proofs treat each tilt as a scalar. Put $f_x=p_m(x)$, $f_y=p_m(y)$ and write $W_i=W_i(x)$, $U_j=U_j(y)$, $D_i=D_i^x$, $E_j=D_j^y$. Keep the scaled polynomials $P,G$ and the coefficients $A_i,V_j,\ell_y,\Gamma,\gamma$ there. In this section $V_m>0$ follows from the gap for $0<t<1$. Section 2 proves it on the entire sampling interval.

For $1\le i\le m$ and $0\le l<m$ take $j=m-i$, $r=m-l$. Set

$$
L_i=A_i(\Theta_i^x-(1-a C_i)f_x),\quad
T_{il}=L_iW_l-A_iS_i(x)D_l,\quad
v_r=V_r/V_m .
$$

Consider the following real polynomial in $x^2,y^2$.

$$
\begin{aligned}
F={}&\sum_{i=1}^m L_i U_j
+\sum_{1\le l<i\le m} T_{il} U_j v_r \Theta_r^y
+\sum_{1\le i\le l<m} T_{il} E_j v_r S_r(y) \\
&+\Gamma f_x f_y\sum_{1\le i<m}2jv_j(W_i(1)-W_i)U_j(1),\\
B(x)={}&\sum_{i=1}^m L_i U_j(1)-1-\frac{4S_m(x)}{5M},\\
J(x,y,t)={}&\frac{G(x,1)}{\gamma} F- B(x)\frac{G(x,y)}{\gamma}.
\end{aligned}
\tag{1}
$$

**Lemma 1.** At any triple of the odd continuation, $J=0$. Its degrees in $x^2,y^2$ are at most $3m-2,m$ respectively.

**Proof.** Apply $\mathcal D_x\otimes\mathcal D_y$ to the numerator of (3) in the exchange calculation. At a triple the result equals $\Gamma f_x f_y (G(x,1)-P(x,1))$, by (9) there. Expand $P,G$ directly in their original rows. After the first contraction the paired coefficient is $T_{il}$. When $i>l$, equivalently $j<r$, the second contraction gives

$$
U_j V_r\Theta_r^y-f_y\Gamma h_l^x U_j(1),\qquad
h_l^x=\frac{4l+1}{1-aB_l}.
$$

This uses (7) there, including the modified top. For $i\le l$, the divided difference of $S_r$ has squared degree $r-1< j$. Orthogonality gives the second contraction $E_j V_r S_r(y)$.

To compute the endpoint terms, let $R_i$ have the meaning in that note. The polynomial $r_i=\sum_{l<i} h_l^x W_l$ equals $P_{2i-1}'/(1-aB_{i-1})$. Thus $S_i=2iW_i+(1-aC_i)r_i$. In the sum $\sum_{l<i} h_l^x T_{il}$ the two occurrences of $r_i$ cancel. The endpoint identity in Proposition 4 there gives

$$
\sum_{l<i} h_l^x T_{il}
=-2i A_i f_x (W_i(1)-W_i).
$$

On the right of the contraction, use exchange and equality of the two corner values to write

$$
G(x,1)-P(x,1)=\sum_{i=0}^m R_i(W_i(1)-W_i)U_j(1).
$$

After subtraction the coefficient difference is $2i A_i-R_i=2j V_j$ for $1\le i<m$, with no contribution at either end. In the other terms for $l=0$ we have $T_{i0}=L_i-A_iS_i(x)D_0$. The part involving $D_0$ sums to zero by $P(x,y)=0$. Division by $V_m$ now gives $F=0$. The equation $G(x,y)=0$ gives the claimed consequence.

The untilted transfer (4) has degrees at most $m-i$ for $\Theta_i^x,D_i$, and similarly in $y$. Thus $L_i$ has degree at most $m$. For $l\ge1$ the two parts of $T_{il}$ have degrees at most $m+l$ and $m+i-l$, both at most $2m-1$. The ordered $y$ factors have degrees $\le j+m-r$ when $j<r$ and $\le m-j+r$ otherwise. The endpoint product in $F$ has degrees at most $2m-1,m$. Finally $G$ has degrees at most $m-1,m$, which proves the stated bounds. $\square$

The factor $G(x,1)$ is positive by [the continuation lemma](../../path.md#3-the-two-remaining-sides). At $y=1$ the subtraction in (1) exactly replaces the first sum of $F$ by $1+4S_m(x)/(5M)$. This first sum can grow rapidly near that edge because its large $U_j(1)$ multiply different projected frequencies. The constant $4/5$ was chosen in exploratory calculations to improve the margin close to $x=1$. No bound on the exploratory calculation enters the proof.

## 2. A holomorphic weight coordinate

Continuation from zero needs exclusion of triples for every $0<t<1$, including the small-weight region where another construction already yields a positive rule. We check two overlapping intervals. For positive real $t\le1$ put $z=M+\delta$ and $h=\delta/t$. In the notation of (12) in the exchange calculation define

$$
\begin{aligned}
\Sigma_1&=\sum_{i=1}^{m-1}
\frac{t(4j+1)C_i z}{(z-C_i)(z-tB_j)(z-tB_{j-1})},\\
\Sigma_2&=\sum_{i=1}^{m-1}
\frac{t(4i+1)C_j(z-t)}{(z-tC_j)(z-B_i)(z-B_{i-1})}.
\end{aligned}
$$

The spectral and top coefficient formulas are

$$
\delta=\frac{tM}{(z-t)(1-\Sigma_1)},\qquad
\gamma=\frac{M}{1-\Sigma_1},\qquad
\frac{V_m}{t h}=\frac{z-t}{z-1}-\Sigma_2.
\tag{2}
$$

Define $t(s)=1/(1+(\exp(s)-1)/(4N))$. On the closed strip $|\Im s|\le\pi/2$, $|t|\le T=4N/(4N-1)$ since $\Re \exp(s)\ge0$. On $|\delta|\le5$ put $Z=M+5$, $z_0=M-5$. Bound the two sums in modulus by replacing $t,z,z-t$ in numerators by $T,Z,Z+T$ and using $z_0-C_i,z_0-TB_j$ and similar positive lower bounds for denominator factors. Denote these two positive sums by $s_1,s_2$.

**Lemma 2.** Suppose that all the indicated gaps are positive and

$$
s_1<1,\qquad
\frac{TM}{(z_0-T)(1-s_1)}<4.99,\qquad
b_0=\frac{z_0-T}{Z+1}-s_2>0 .
$$

Then the spectral value $\delta$ and (1) extend holomorphically as functions of $t$ to the closed disk $|t|\le T$, and hence to the indicated strip in $s$.

**Proof.** In the disk $|\delta|\le5$ the right side of the first formula (2) is holomorphic in $\delta$ and bounded by $4.99$. By Rouché's theorem the fixed point equation has exactly one root counted with multiplicity. That root is simple, so the local holomorphic branches in $t$ agree on overlaps. Composition with $t(s)$ gives the extension in $s$. For real $0<t\le1$ the fixed point is real by conjugation and positive by the formula. It coincides with the root in (12) there by uniqueness. For $t=0$ define $h=M/((z-t)(1-\Sigma_1))$ as throughout the disk. Then $\delta=th$ and $h(0)=1$. Use the holomorphic coefficients

$$
\widetilde V_j=\frac{\gamma(4i+1)}{(z-tC_j)(z-B_i)}\quad (1\le j<m),\qquad
\widetilde V_m=h\left(\frac{z-t}{z-1}-\Sigma_2\right).
$$

Thus $V_j=t\widetilde V_j$ and $v_j=\widetilde V_j/\widetilde V_m$ extends across zero because $|\widetilde V_m|\ge |h|b_0>0$. The coefficients $A_i$ at inner indices and $\Gamma$ have explicit factors $t$. No remaining denominator vanishes. $\square$

The routine `strip` in [the checker](proof.cpp) checks these assumptions. It also verifies $|J|<10^6$ throughout the strip, uniformly for real $x,y\in[0,1]$. We give the bound in detail. For an angle coordinate $x$ write $u=\sqrt{1-x^2}$ and $q_x=\max(1/N,u)$. The corresponding notation at $y$ is $v,q_y$. Use scaled factors

$$
X_i=A_i q_x P_{2i}'(x),\quad D_l^\ast=xD_l/q_x,\qquad
Y_r=v_r q_y P_{2r}'(y),\quad E_j^\ast=yE_j/q_y .
$$

They leave $X_iD_l^\ast=A_iS_iD_l$ and $Y_r E_j^\ast=v_rS_r E_j$ unchanged. The regular Legendre state $(P_k,uP_k'/k)$ has norm at most one by the rotation and contraction recurrence. Also $|P_{2i}'|\le C_i$ by the Legendre expansion, so $q_x|P_{2i}'|\le 2i$. The state $(\Theta_l^x,Q_l^x)$, with $Q_l^x=-xJ_l^x/u$ in (4) there, is a contraction of $(1,0)$. Thus

$$
D_l^\ast=\frac{x\Theta_l^x+(z-C_l)u Q_l^x/(2l)}
{(z-B_{l-1})q_x},\quad
|D_l^\ast|\le \frac{N+1}{z_0-B_{l-1}}+\frac1{2l}.
$$

Use $z-C_l=z-B_{l-1}-2l$. For $E_j^\ast$ the first fraction in the bound becomes $T(N+1)/(z_0-T B_{j-1})$. The scaled formulas extend to the endpoints by the recurrence.

The routine uses $|\gamma|\le M/(1-s_1)$, $|\Gamma|\le T|\gamma|/z_0^2$, the direct bound on $|A_i|$ from its formula, $|L_i|\le4|A_i|$, and

$$
|v_j|\le\frac{(Z+T)(4i+1)}{(z_0-T C_j)(z_0-B_i)b_0},
\quad
|W_i|,|W_i(1)|\le 1+\frac{B_{i-1}}{z_0-B_{i-1}} .
$$

For $U_j$ replace the second fraction by $TB_{j-1}/(z_0-TB_{j-1})$. Bound $G(x,1)/\gamma$ by $1+2s_3$, where

$$
s_3=\sum_{1\le i<m}\frac{T(4i+1)C_j}{(z_0-T C_j)(z_0-B_i)}
\left(1+\frac{B_{i-1}}{z_0-B_{i-1}}\right).
$$

Indeed $G(1,1)=\gamma$ extends by holomorphy. The bound for $G(x,y)/\gamma$ adds $2T M((Z+T)/(z_0-1)+s_2)/(z_0-T)$ for the terminal derivative. All other bounds are direct triangle inequalities in (1). In the first running sum use $1+\sum_{l<i}W_l v_r\Theta_r^y$ with the sum restricted to $l\ge1$. Its 1 incorporates the first sum of $F$.

For a selected integer $7\le L\le12$ with $e^L\ge 1+12N$ take $s=L(1-\cos\omega)/2$. Thus $0\le\omega\le\pi$ covers $1/4\le t\le1$ and possibly smaller positive weights. The complex strip $|\Im\omega|\le3/L$ maps into the preceding strip since $L\sinh(3/L)\le7\sinh(3/7)<\pi$. Moving the Fourier contours to the two edges bounds the coefficients of (1) by $10^6 e^{-3|k|/L}$. Truncating to $d_t=9L$ leaves absolute error at most

$$
2\cdot10^6 e^{-27}/(e^{3/L}-1)<1.6\cdot10^{-5}.
$$

Together with $x=\cos(\alpha/2),y=\cos(\beta/2)$ this gives an even real trigonometric polynomial $Q$ in three variables with degrees $3m-2,m,9L$. Here and below these are upper bounds.

For the second interval take $t=(1+\cos\omega)/8$ so $0\le t\le1/4$. On $|\Im\omega|\le5/2$ we have $|t|\le(1+\cosh(5/2))/8<1$. The same disk bound for $J$ applies. Truncation at $d_t=11$ has error at most $2\cdot10^6 e^{-55/2}/(e^{5/2}-1)<3\cdot10^{-7}$. This is within the same allowance. The checker in `small` mode stores $\widetilde V_j$ in place of $V_j$ throughout and restores the factor $t$ wherever the unscaled coefficient occurs. Only $0<t<1$ is needed for the node implication of Lemma 1.

## 3. Passing from samples to the continuum

The uniform grid in $\alpha,\beta,\omega$ has $6m,2m,13L$ equal subintervals of $[0,\pi]$ in those variables on the first weight interval. On the second interval replace $13L$ by $16$. Use even reflection at each end, hence periodic extension. For each variable independently write $D$ for the grid difference

$$
(DQ)(s)=\frac{2Q(s)-Q(s+h)-Q(s-h)}4
$$

with grid spacing $h$. In this section letters $D,h,s$ refer only to interpolation. This difference, also defined off the grid, has operator norm at most one for the supremum norm.

### 3.1 A one-dimensional interpolation lemma

Let $d$ bound the degree in one variable. Write $a=dh/2<\pi/2$, $b=\sin^2 a$ and $c=1/\cos a$. The sharper Bernstein inequality for real trigonometric polynomials gives

$$
\Vert Q\Vert_{\infty}\le c\max_{\mathrm{grid}}|Q|,\qquad
\Vert DQ\Vert_{\infty}\le b\Vert Q\Vert_{\infty}.
\tag{3}
$$

For completeness, normalize $|Q|\le1$. The function $\arccos Q$ is Lipschitz with constant $d$. Indeed one can first take $|Q|<1$ and then pass to the limit. At any point compare $Q$ to a cosine of frequency $d$ with the same value and derivative sign. If the derivative magnitude of $Q$ were larger, the difference would have three crossings in that interval between consecutive extrema of the cosine, since the sign near the comparison point would oppose the required crossing. The other $2d-1$ intervals each have at least one crossing. Multiplication by $e^{ids}$ turns the difference into an ordinary polynomial in $e^{is}$ of degree at most $2d$, a contradiction. Thus $|Q'|\le d\sqrt{1-Q^2}$. Applying the Lipschitz estimate to a point of absolute maximum and its nearest grid point gives the first bound. Two values a distance $h$ apart differ by at most $2\sin a$. Apply this first-difference bound twice, with the corresponding normalization, to prove the second.

Consider consecutive grid points $s_0,s_1$ and the point $(1-u)s_0+u s_1$ between them. For a Fourier mode of frequency $k$ the value there is the sum of the endpoint values with respective multipliers $A_{1-u}(z)$ and $A_u(z)$, where

$$
\xi=kh,\quad z=\sin^2(\xi/2),\qquad
A_v(z)=\frac{\sin(v\xi)}{\sin\xi}
= v\sum_{j\ge0} z^j \prod_{i=1}^j \frac{i^2-v^2}{i(i+1/2)} .
\tag{4}
$$

The constant mode uses the continuous value at zero. The interpolation identity follows by using the two exponentials $1,e^{i\xi}$ at the endpoints. To see the series, $A_v$ satisfies $z(1-z)A_v''+(3/2-3z)A_v'-(1-v^2)A_v=0$ by differentiation, with initial value $v$. Substitution gives the displayed coefficients. The series converges for $|z|<1$.

All coefficients are nonnegative. Their sums over the two endpoints are coefficientwise bounded by the series of $(1-z)^{-1/2}$. Indeed $A_u+A_{1-u}=\cos((u-1/2)\xi)/\cos(\xi/2)$. For $0\le v\le1/2$, the derivative in $z$ of $\cos(v\xi)$ is $-2v A_v(z)$, which proves the coefficientwise claim.

Since $D$ multiplies the mode by $z$, (4) is an interpolation formula using the differences $D^j Q$ at the endpoints. Its terms of order zero are linear interpolation. Relative to the linear interpolation weights the terms of order one have nonnegative coefficients at most $2/3$. For all terms of order at least two together the absolute error is at most

$$
c\frac{c-1-b/2}{b^2}\max_{\mathrm{grid}}|D^2 Q|.
\tag{5}
$$

In fact (3) bounds $\Vert D^j Q\Vert_{\infty}$ by $b^{j-2} c\max_{\mathrm{grid}}|D^2Q|$ for $j\ge2$. Summing the coefficientwise bound proves (5). The expression multiplying the maximum increases with $b$ by its power series. It is below $.93$ if the grid has at least $2d$ subintervals and below $3.15$ for at least $1.4d$ subintervals. For the first number take $a=\pi/4$. For the second take $a=5\pi/14$, giving $c<2.305$ and $b<.812$, or directly use $2.3047<c<2.3049$ and $.8117<b<.8118$ in (5). These inequalities follow from the cosine Taylor series.

### 3.2 The product grid

Use (4) independently along each coordinate. Write $D^r=D_\omega^{r_1}D_\alpha^{r_2}D_\beta^{r_3}$. At a grid vertex $P$ put

$$
H(P)=Q(P)+\sum_{r\in\lbrace 0,1\rbrace ^3\setminus\lbrace 0\rbrace }
(2/3)^{r_1+r_2+r_3}\min(0,D^r Q(P)).
$$

The terms in the three expansions with no index above one are bounded below by the multilinear interpolation of $H$. To estimate the other terms, group every index above one into class 2. Use coefficient bounds $A=(1,.667,.93)$ for either spatial variable and $B=(1,.667,3.15)$ for the weight. Let $\mathcal J$ consist of the triples from $\lbrace 0,1,2\rbrace^3$ with $\max r_i=2$. Then

$$
Q\ge\min_{\mathrm{grid}}H
-\sum_{r\in\mathcal J}
B_{r_1}A_{r_2}A_{r_3}\max_{\mathrm{grid}}|D^rQ|.
\tag{6}
$$

Indeed for each variable in class 2 use (3) and then (5), with all other coordinates fixed. For each index zero or one the sum of endpoint coefficients is at most $1$ or $2/3$, respectively. The difference operators commute. This proves (6) with just 19 global maxima. It also explains why one may use the sign in $H$ locally while using absolute values for the remaining terms.

## 4. Arithmetic and reproduction

Use Clang with C++20, binary64 round to nearest with gradual underflow, correctly rounded basic operations, no contraction or reassociation, and enabled assertions. The proof depends on these arithmetic assumptions.

### 4.1 Spectral root and angle states

The routine `Ball` follows [the exchange arithmetic](../exchange.md#63-implementation-and-arithmetic). It uses the same midpoint and sum, product and quotient radii with final padding

$$
(p+4\cdot10^{-16}|x|)(1+10^{-12})+10^{-280}.
$$

Here $p$ is a computed radius and $x$ a midpoint. The positive division midpoint must exceed $10^{-6}$ and twice its radius. Thus the denominator difference is at least $5\cdot10^{-7}$ and relative losses in the bounded number of operations on radii remain below $10^{-13}$. At the guarded magnitude $10^{20}$ even a subnormal error $10^{-307}$ times that magnitude divided by $5\cdot10^{-7}$ costs at most $2\cdot10^{-281}$. As in the exchange calculation, all nontrivial input constants are exact or given explicit radii.

The trigonometric arguments in `cospi` use symmetry to stay in $[0,\pi/2]$, with the same degree-30 Taylor estimate as there. The exponential routine uses 82 terms after the constant, with error below $10^{-25}$ by $e^{12.1}(12.1)^{83}/83!$. The check selecting $L$ has slack one in the lower bound for $e^L$. The spectral bisection is only a proposal. The two signs tested with balls give rigorous enclosures at the exact sample weight. The dyadic bracket after 44 halvings has width $4.5\cdot2^{-44}$, so the extra tenth of the chosen radius (at least $10^{-12}$) covers its half width and the endpoint roundings.

In `Table` each pair of trigonometric inputs has component error at most $2\cdot10^{-14}$ by assertion. The forward state at index $k$ is $(P_k,uP_k'/k)$ with initial value $(1,0)$, and a step rotates by the angle after multiplying the second entry by $k/(k+1)$. The backward state from degree $N$ starts at $(1,0)$ and rotates before multiplying its second entry by $(k-1)/k$. At even $k=2i$ these are the two transfer entries $(\Theta_i,Q_i)$ of Section 2. Both exact maps are contractions. On approximate inputs of norm at most $1.01$ the matrix error from the trigonometric inputs is below $4\cdot10^{-14}$, and fewer than 16 operations on entries of size below 2 add less than $10^{-14}$ in norm. Hence an error $10^{-13}$ per step suffices inductively, keeping the norm below $1.01$ since $N\le512$. The enclosure used is $10^{-13}N$. Derivatives in `c,e` are accumulated from the even and odd Legendre expansions in balls. The numerical scales for $q_x,q_y$ are taken as fixed positive doubles in the sample computations. They cancel exactly in the target algebra, independently of their choice.

### 4.2 Running sums

In `Level`, the real grid arrays are organized by index $i$, with $j=m-i$. For each horizontal point store $L_i,X_i,W_i,D_i^\ast$. For each vertical point store $U_j,v_j\Theta_j^y,E_j^\ast,Y_j$. In `sample` the forward loop forms

$$
\sum_i U_j\left(L_i\left(1+\sum_{1\le l<i}W_l v_r\Theta_r^y\right)
-X_i\sum_{1\le l<i} D_l^\ast v_r\Theta_r^y\right).
$$

The backward loop adds

$$
\sum_{1\le i<m}E_j^\ast\left(L_i\sum_{i\le l<m}W_l Y_r
-X_i\sum_{i\le l<m}D_l^\ast Y_r\right).
$$

The first backward accumulator at the end equals $\sum_{1\le l<m}W_l Y_r$. Multiplication by $V_m y/(\gamma q_y)$ and addition of the two pure terms supplies $G(x,y)/\gamma$. The remaining univariate and rank-one terms are exactly those of (1).

Only midpoint operations run in the double spatial loop. For each stored factor the program takes the maximum absolute midpoint and maximum radius separately over its coordinate. It runs the same recurrence on those bounds with all subtractions changed to additions. This gives a uniform error radius `bound.F.r` on the entire spatial grid. Indeed each positive rounded midpoint so obtained dominates the absolute value of the corresponding signed rounded midpoint, by monotonicity and symmetry of round to nearest. The sum and product radius formulas are monotone in the absolute midpoints and radii, so this comparison applies inductively through every operation. All divisions precede this loop. The program handles eight positions at a time. The spare entries in the final block are ignored.

### 4.3 Grid errors

For each order `err` is the maximum sample radius over weights. The samples of $Q$ are within $e=\mathrm{err}+1.7\cdot10^{-5}$ of the computed numbers, with at least $10^{-6}$ of this allowance reserved for rounding in the grid comparisons. Each difference has norm at most one on samples. The error of any sampled $D^r Q$ from those sample errors is therefore bounded by the same quantity. The Lipschitz constant of the local expression $H$ in the sample norm is at most $(1+2/3)^3<5$. In `check`, differences use even reflection in the three variables. It suffices to retain the last five weight slices, as no stencil reaches more than two steps from its center. The maxima are recorded in `extras`.

The sample magnitudes are checked to be below 10. Each difference calculation uses at most ten operations on terms of size at most 200, with at most six successive applications. Rounding here, in the seven local corrections and in the final sum of 19 maxima is below $10^{-8}$ in total. For example one difference has absolute error below $10^{-12}$ before propagation, the stencil norm is one, and the sum of all 27 comparison weights is below 34. The decimal upper bounds in (5) have strict slack greater than $10^{-5}$. The code subtracts $6e$ from the local lower bound and adds $e$ to each of the tail maxima. It requires a remaining margin above $.0001$. By (6) and the Fourier tail estimate this certifies $J>0$ on the entire square at every real weight in the represented interval. By Lemma 1 and [continuation](../../path.md#4-continuation-of-the-nodes-and-weights) this proves the square claim at the certified orders.

### 4.4 Reproduction

Run from this folder with assertions enabled.

~~~sh
clang++ -std=c++20 -O3 -ffp-contract=off proof.cpp -o proof
./proof 17 128 > results.txt
./proof 17 128 small > small.txt
~~~

The two bounds on the command line are inclusive. One output line per order gives the sample dimensions, peak, largest arithmetic error, minimum of the local expression, upper bound on the tail comparison and certified margin. The program aborts on any failed check.

On arm64 macOS with Apple Clang 21.0.0 the [first interval run](results.txt) accepted all 112 orders $17\le m\le128$. The smallest printed margin was $.04501085$, at $m=17$, and the largest reported arithmetic radius was below $4.4\cdot10^{-6}$. There were 11,435 weight slices and 901,380,983 sampled points. The [small-weight run](small.txt) passed at the same orders with 1,904 slices and 145,082,896 points. Its smallest printed margin was $.44060618$ and the largest reported arithmetic radius was below $10^{-6}$.

As an optional consistency check, with Python 3.10 or later run

~~~sh
python3 -B moments.py
~~~

It should print `PASS 45 rational moment tests`. The [script](moments.py) uses the monomial transfer from [the exchange checker](../exact.py) and compares the two running sums with the direct moment contraction. It includes the off-root endpoint correction and the residual of the first node substitution. These tests cover $2\le m\le10$ with both endpoints and interior coordinates. They do not enter the continuous sign certificate.
