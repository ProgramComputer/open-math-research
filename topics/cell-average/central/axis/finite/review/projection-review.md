# Independent review of the projected determinant and the order-nine certificate

Agent-assisted open review, 26 December 2026, [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). **Pass for the corrected [projection proof](../projection.md), [sampling criterion](../sampling.md) and the full grid certificate at $m=9$.** No Lean or Rocq verification.

The target is [Cui, Ding and Wu, Conjecture 3.2, v1, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20), restricted to total degree and equal weights. The new finite conclusion covers $n=17$, hence $k=34,35$. The all-order conclusion is a necessary condition on a real interior obstruction. After ordering $x\ge y$, its radii satisfy $0<a<512$ and $a\le b<4096$. This gives no upper bound on $m$. The all-order equal-weight problem and the general conjecture remain open.

## Corrections during review

* In (2) of the projection proof the earlier estimate with $\pi$ gave $9.7116$ at $m=4096$, above the claimed $9.6$. Retaining both omitted endpoint intervals in the convexity integral saves $2\sqrt{2/m}$ before multiplication by $3.01$. The revised bound is below $9.579$ and decreases thereafter.
* In Section 4 the sum from $j=0$ of $h_j/g_j^\ast$ is $z/k-1$. The earlier $z/k-z/(z-1)$ starts at $j=1$. Thus the last term of the full identity is $\gamma k W_m(x)$. Since $k|W_m(x)|\le z$, the corrected full sum has magnitude below 6. Removing $j=0$ still leaves the claimed bound $6.01$.
* The projection now uses the same second solution throughout the shift argument. The sampling proof uses the directly available disk separation $3m-1$ in place of $3m$. The latter would have required a further lower bound on $d$. Both clarifications preserve the estimates.

I made these changes after checking the submitted drafts. The two original verification programs were unchanged.

## 1. Projection at a common zero

I used the [reviewed exchange identity](README.md) and its normalization relative to the [deformation](../../../deformation.md). At simultaneous kernel zeros, the extension without the extraneous multiple of $q(x,y)$ has value $u^2v^2(\gamma\ell_z)^2 W_z(s,t)$ for every independent constant shift of the two Legendre solutions. Its products contain at most one shifted factor from each coordinate. The mixed expression $\Omega$ is linear in the first-coordinate $L$ values, and the brackets involving $c_r L_j-U_r W_j$ are linear in the second-coordinate pair. The Wronskian is invariant under the shifts.

For a coordinate $X$ replace the constant and linear coefficients in its shift by contraction against $(-p(X),Z_{2m}(X))$. This sends $T_i,U_i,L_i$ to $\theta_i,H_i,\xi_i$. In particular $L_m(x)/x$ maps to $1/k$. The first part of $E$ acquires a negative sign from the constant in the $y$ coordinate. The second acquires $p(x)p(y)$. Both $J$ and $K$ have the displayed signs since $c_r\xi_j-H_r W_j=p(U_r W_j-c_r L_j)$. The result at simultaneous kernel zeros is exactly

$$
F=p(x)p(y)u^2v^2(\gamma\ell_z)^2 W_z(s,t).
$$

No division by either value of $p$ is needed. In particular positivity excludes any interior triple. The converse implication is unnecessary.

The convention at degree zero follows by $P_0=1$, $s_X Z_0'=1$ and $Z_1=XZ_0-1$. At all later degrees the transfer is a rotation followed in matrix order by the diagonal rescaling in Lemma 1. Substituting the top row $(A,B)$ into the two solutions gives $\theta_i=A$ and $s_X(pZ_{2i}-Z_{2m}P_{2i})=-\sqrt{s_X}B/\max(1,2i)$. Decomposing each diagonal into the identity and reflection shows that the frequencies are even and bounded by $2(m-i)$. For the second entry, $\sqrt{s_X}\sin(N\arccos X)$ is an odd polynomial if $N$ is even, so division by $X$ gives an even polynomial. This verifies the two-step recurrence and its use at both endpoints by polynomial continuity.

## 2. Excluding the large-radius region

I used the [first tail bound](tail-review.md) and the [odd-degree energy estimate and derivative split](unequal-review.md). For $b\ge4096$ one has $u/v<1/8$, $x>.992$. The odd-degree estimates for the split in (6) of the mixed-scale proof need no lower bound on $a$.

* For $i>j$, $2C_i/[(4i+1)(M-C_i)]\le1/(4j)$ follows from $2C_i/(4i+1)\le i+1/4$ and $M-C_i=j(2m+2i+1)$. The two reciprocal corrections improve the $j=1$ bound to below $.151$. The cases $j=1$ and $j\ge2$ then give $j|R_i|\le3.001\cdot2.002\max(5\cdot.151,3\cdot.251)<4.7$.
* The imaginary-part expressions for $H_r,G_{rj}$ give the factor $1/\sqrt{\pi b}$ in (3). For $j=m$, the normalized $L_m$ bound is at most $[2m(1+.5/b)+\delta v]/(kv)\le1.01/v$. For $N_j$, the mixed derivative split gives $1.05/x<1.07$. The weights in the expansion of $V_j$ sum to $B_{m-1}-B_{j-1}+k=g_j^\ast$. If $hu\ge1$, the squared derivative allowance in units of $hu$ is at most $4.5\cdot16/(15\pi)<1.4^2$. Together with the direct transfer estimate for $hu<1$, this gives the two consecutive-difference bounds in (5).
* For the short sums I used $S/m\le[9.41(1+\log m)]/m+4/b$. The two halves in the bound on $\sum |R_i|d_j(v)|D_i(x)|$ give a total below $.051199$ using $u/v\le1/8$. On the upper half $m|D_i|<.690$. These imply $|\Delta|<.002022$. The exchange equation has denominator at least $2m-300$, giving $v|W_m(x)-W_m(y)|<.002508$. The two halves of the sum with $\alpha_i$ contribute at most

$$
4.7\cdot2.01\left(\frac{1+\log m}{m}+\frac{.85}{b}
+\frac{1.001\cdot1.65}{2}\right)<7.826 .
$$

This suffices for (7). The two inner sums for $K$ cost less than $76.736$ and $37.664v/m$ respectively. Their use with (6) and (7) gives $|K|<.052602$.

In (9), substituting $D_j=N_j+1/g_j^\ast$ gives the cancellation with $(2m/k)\alpha_j W_m(y)$ and leaves the term with $+2my/k$. The first main term exceeds $.99663$. The next two lines cost less than $.004792$ and $.044975$. For the remaining long sum I checked the corrected constant part above. Factoring $z-C_i$ and $z-B_j$ with $C_{m+\epsilon}=z$ gives the stated log-convexity since $\epsilon<.001$. The variation bound including the two jumps to zero is below $21.977$. In summation by parts one pairs the differences of $p_i^\ast$ with $V_{j-1}Z_{2i+1}$, and the differences of $V$ with $p_i^\ast Z_{2i+1}$. The first product is bounded by $\sqrt{2\pi}\sqrt{u/v}$, also using the corresponding endpoint values. This gives the bound $.360301$ before multiplication by $A$. Finally $u^2\log(2/u)$ increases on $(0,1/8]$ and $u^2/\sqrt a=u^{3/2}/\sqrt m$. Thus $|D_0(x)|<.044289$. The factor $|1-W_m(y)/W_m(1)|$ is at most 2, so $|E|<.161323$. The rounded allowances in the proof leave $F>.3619$ at a putative triple, a contradiction.

## 3. Sampling proof

Write $h=H(y)$ for the denominator. In squared coordinates $x^2,y^2$, both the exchange difference and $A$ have bidegree at most $(m,m)$, $h$ has bidegree at most $(0,m)$, and $hB$ has bidegree at most $(m,2m)$. For $J,K$, the pair $c_r\xi_j-H_r W_j$ is even and has degree at most $2m$ in $y^2$. The other factor has degree at most $2m$ in $x^2$. The endpoint term satisfies these bounds too. This proves the bound $(2m,3m)$ on $hF$ and then $(5m,3m)$ after the two angular substitutions. At $\delta=0$ the inner $A_i,R_i$ vanish, leaving $G=1$.

On the complex disk the expression to continue is $hF/(2m)$ with $h\widetilde W_i$ formed as a product. No assumption that $h$ stays nonzero on that disk is required. The numerator in $A_i$ has magnitude at most $1.25m\cdot3m^2\cdot4m$, and its two denominator gaps are at least $23m/8$ and $m$. The top coefficient is identically 1. The reflection representation gives $|sJ_i|\le 2m$ by $|\sin(2k\arccos X)|\le2kX$ on the real cell. Thus $|D_i|\le1/m+6m$, and $|W_i|\le1+B_{i-1}/m$. I checked the product bounds and the counts of single and double sums. Dividing the resulting upper bound on $|G|$ by $m^{16}$ gives at most

$$
\frac12\left(\frac{700\cdot60000}{m^2}
+400\left(\frac{200}{m^7}+\frac{2800}{m^4}+270000\right)\right)<10^8.
$$

On the annulus the distance in $\delta$ from $d/2$ is bounded by $(d/4)(m-1+1/(m-1))<m$. The sum of both Laurent tails beyond order 36 decreases for $m\ge8$ and is below $3.54\cdot10^{-9}$ at 8. The truncation remains real and even in each angle, with the first two frequency bounds unchanged.

For a real trigonometric polynomial the sinusoid comparison in the draft gives the first derivative bound. At a matching point a strictly steeper derivative forces two extra crossings between neighboring extrema. Applying the bound again to the derivative controls the second derivative. The closest grid point to an absolute maximum on the circle lies within $\pi/(2N)$ by evenness. Taylor's formula therefore gives the stated loss in each variable. Successive applications yield the product of the three positive retention factors. Both the grid error and the final restoration of the discarded modes must be included. With the draft parameters the continuum error from the center is less than $2.288334<2.3125$. For fixed margins the operation count of the original algorithm is $O(m^3)$, using the four running sums. This is an arithmetic count with no uniform precision guarantee.

## 4. Independent order-nine certificate

At $m=9$, the scalar equation at $z=174$ gives $2134519580090816333/2200327783907451408<1$. Its strict decrease proves that $\delta\in[0,3]$ covers the full deformation.

I checked the [binary64 implementation](../grid.cpp). Its real midpoint products use the ordinary ball error $r(|b|+q)+|a|q$, and the quotient uses denominator $b-q$ with $b>2q$ and $b>.5$. These conditions imply $b-q>.25$. For the quotient, replacing $|a/b|$ by its rounded value affects only a positive numerator term. Under the stated rounding assumptions the radius slack covers these losses. In particular fewer than 20 factors with relative error at most $2^{-52}$ can enter a positive radius term. Subnormal roundoff, even after multiplication by $10^{20}$ and division by $.25$, is smaller than the absolute padding. The last comparison has slack greater than $.0009$. The coefficients of the four running sums give $K$ on expanding the two brackets, and the program updates those sums only after using the current index. I reproduced the printed maximum distance plus radius $1.93166316099$ and maximum radius $2.3807109997\cdot10^{-7}$.

I also wrote a [separate integer interval checker](check_grid.cpp) for all 5,563,216 points. It uses the squared arguments directly, obtains the projected functions from the two ordinary Legendre recurrences, evaluates both exchange differences from $q$, and sums the triangular expression for $K$ without the four running sums. It stores $P_{2i-1}/X$ and $Z_{2i}/X$ with $Z_0=0$ at evaluation and $s_X Z_0'=1$. These are polynomial recurrence values. No numerical division by $X$ occurs. Its two projection formulas are

$$
\theta_i=p\thinspace s_X Z_{2i}'-s_X Z_{2m} c_i,\qquad
D_i=\frac{\theta_i+(z-C_i)s_X(p Z_{2i}/X-(Z_{2m}/X)P_{2i})}{g_i^\ast}.
$$

The checker uses closed intervals with endpoints in units of $2^{-48}$. Addition and subtraction are exact, multiplication uses all four endpoint products and signed shifts with outward rounding, and the two divisions use integer floor and ceiling with positive denominators. All intermediate products of signed 64-bit endpoints fit in signed 128 bits. Assertions check each narrowing conversion. Machin's identity encloses $\pi$ between the two decimal rationals used for the starting interval. The Taylor error through degree 21 is below $1.571^{22}/22!<2^{-48}$. The integer check gave

$$
\frac{107196055643860}{2^{48}}\le G\le\frac{1182413756209186}{2^{48}}
$$

at every grid point. In particular $|G-37/16|<97/50<1.966$. This second certificate suffices for the same continuum test independently of the binary64 error analysis.

For the two axes, the [reviewed axis argument](../../axis-review.md) applies at $m=9$. The order-nine check again gave cap $2.8$ and the three margins $2.6157926,\ 0.75564755,\ 0.21166711$, each above the allowance. The absence of both axis and interior triples throughout the deformation implies positive definiteness at the target by the [reviewed continuation argument](../../../paths-review.md). This establishes the two stated total-degree cases at equal weights.

## 5. Reproduction

Use Python 3.10 or newer with assertions enabled. The grid checks require Clang with C++17, C++20 and signed 128-bit integer support. The first grid check assumes the IEEE binary64 conditions in [the sampling proof](../sampling.md). The last command needs NumPy. From this review directory run

~~~sh
python3 -B ../projection-check.py
python3 -B check_projection.py
python3 -B run_grid.py
(cd ../.. && python3 -B -c 'import finite as f; print(f.cap(9), f.one(9,*f.params(9)))')
~~~

I used Python 3.13.5, NumPy 2.5.5 and Apple Clang 21.0.0. The first command passed all 115 rational transfers. The [constant checks](check_projection.py) use rational upper and lower bounds and print one pass per comparison. The [grid runner](run_grid.py) builds both implementations in a temporary directory and prints their two pass lines, including the integer endpoints above. The last command reproduces the three axis margins.
