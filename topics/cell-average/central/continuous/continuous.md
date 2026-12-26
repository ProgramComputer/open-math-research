# Positive cubature at unequal weights in total degrees 8–33

Partial theorem for [Cui, Ding and Wu, Conjecture 3.2, arXiv:2212.05045v1, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20) and [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). 26 December 2026 UTC. See the [independent agent-assisted review](review.md). No Lean or Rocq verification.

The authors' [ratio and definition of criticality](https://arxiv.org/pdf/2212.05045v1#page=16) concern polynomials nonnegative on the closed square. Let $I$ denote uniform probability integration on $[-1,1]$ and $E$ the mean of the two endpoint evaluations. Set $C=I\otimes I$, $X=E\otimes I$, $Y=I\otimes E$, and $B_\theta=(1+\theta)X+(1-\theta)Y$.

**Theorem 1.** Suppose $8\le k\le33$, $n=\lfloor k/2\rfloor$, and $0<|\theta|<1$. In ordinary total degree,

$$
\inf_{0\ne p\in\mathbb P^k,\ p\ge0}\frac{C(p)}{B_\theta(p)}
=\min_{0\ne q\in\mathbb P^n}\frac{C(q^2)}{B_\theta(q^2)} .
$$

A zero denominator means $+\infty$. With $\omega$ the common value, $C-\omega B_\theta$ has a positive cubature through degree $k$ at $n(n+1)$ distinct interior points. These points lie on the zero set of a minimizing $q$.

This statement excludes equal weights. In particular, the reported equal-weight proof for degrees eight and nine by [Korea Superintelligence Labs, v1, 30 August 2026](https://lean.up.railway.app/papers/ocad-pk-v1.pdf) is outside the claim. We make no assertion about priority, the general conjecture or observed solver performance.

**Corollary.** For $10\le k\le33$ the equality in Theorem 1 and existence of a minimizing square hold throughout $[-1,1]$.

**Proof.** For $\theta\ge0$ put $t=(1-\theta)/(1+\theta)$. Among roots $q$ of degree at most $n$ set

$$
Z(t)=\max_{C(q^2)=1}\bigl(X(q^2)+tY(q^2)\bigr).
$$

The constraint is a compact sphere in a finite-dimensional space because the area integral of a nonzero square is positive. The maximum is attained, is at least $1+t$ by testing $1$, and is Lipschitz in $t$ with constant $\max_{C(q^2)=1}Y(q^2)$. For every fixed nonnegative test $p$, Theorem 1 gives

$$
X(p)+tY(p)\le Z(t)C(p)
$$

on $0<t<1$. This inequality survives at both endpoints by continuity. At either endpoint, the square of a maximizer attains equality with positive denominator. Exchanging coordinates treats $\theta<0$. The one-direction cases also follow from the authors' [Theorems 5.1 and 5.2](https://arxiv.org/pdf/2212.05045v1#page=23). We do not infer a distinct-node count at equal weights or require a simple eigenvalue.

## Strategy

Exchange the variables so that $\theta>0$ and write $t=(1-\theta)/(1+\theta)$. The [continuation construction](../path.md) starts at $t=0$ with a product rule. Two moving polynomials determine its nodes. A determinant gives each weight times the Jacobian at its node. A zero weight or a collision forces the determinant to vanish.

We make two changes to certify *all* intermediate parameters. First, squaring the spatial coordinates identifies a whole reflection orbit with one point. This avoids a degeneracy as $t$ approaches 1 in odd half-degree. We must now guard against a point crossing an axis. Second, we search for a polynomial combination of the two defining equations and the determinant that approximates 1 with error strictly below 1 throughout a box. This excludes their common zeros without locating any node. The same procedure applies on the sides. The [checker](check_continuous.py) proves the bounds by integer arithmetic over 101 parameter intervals. Its floating-point operations only propose polynomials.

We give the details independently of any comparison of leading eigenvalues. A positive rule and a square in its kernel already give both inequalities in Theorem 1.

## 1. Two polynomials in the kernel of the residual

Write $n=2d+e$, $e\in\lbrace 0,1\rbrace$. We choose $z$, then set

$$
a=1/z,\qquad b=t/z,\qquad
L=C-aX-bY=\mu_a\otimes\mu_b-ab E\otimes E,\qquad \mu_h=I-hE .
$$

The last term is particularly simple on each parity block. On two polynomials of the same parity in each variable it subtracts $ab$ times the product of their values at $(1,1)$.

Use Legendre polynomials $P_j$ with $P_j(1)=1$. Put

$$
c_j=(j+1)(j+2)/2,\qquad
D_j=P_{j+1}'=\sum_{0\le i\le j,\ i\equiv j\bmod 2}(2i+1)P_i,
\qquad K_j(h,x)=\frac{D_j(x)}{1-hc_j} .
$$

Use $D_j=K_j=0$ for $j=-1,-2$. Since $I(P_i^2)=1/(2i+1)$ and $D_j(1)=c_j$, $K_j$ reproduces evaluation at 1 against $\mu_h$ on the parity of $j$ through degree $j$. The difference $K_j-K_{j-2}$ annihilates the preceding degrees of that parity. We also need

$$
F_j(h,x)=(1-hc_j)P_j(x)+hD_j(x).
$$

It equals 1 at $x=1$ and is orthogonal to all lower degrees under $\mu_h$. This follows by the same reproduction formula and parity.

**Lemma 2.** For $0<t<1$ there is a unique $z>M=c_n$ satisfying

$$
1=\sum_{i=0}^d
\frac{tz(4i+1)c_{n-2i}}
{(z-tc_{2i})(z-tc_{2i-2})(z-c_{n-2i})}. \tag{1}
$$

Define

$$
R_{a,b}(x,y)=\sum_{i=0}^d K_{n-2i}(a,x)
\big(K_{2i}(b,y)-K_{2i-2}(b,y)\big),\qquad q=ab R_{a,b}.
$$

Then $q(1,1)=1$ and $L(qh)=0$ for $h\in\mathbb P^n$. The functions $z$ and $q$ extend analytically to $t=0$ with values $M$ and $D_n(x)/M$.

*Proof.* Each summand in (1) decreases strictly from its value at the left limit to zero. Indeed $z/(z-tc_{2i})$ is nonincreasing and the two remaining reciprocal factors decrease strictly. The first summand diverges at $M$, giving existence and uniqueness. For positive $t$ the derivative with respect to $z$ is negative. Near zero write $T(t,z)$ for the sum with $i\ge1$. Equation (1) becomes

$$
z=\Phi(t,z)=M+\frac{tM}{(z-t)(1-T(t,z))}. \tag{2}
$$

At $(0,M)$ the denominators are positive and $\partial_z\Phi=0$. The implicit function theorem gives the analytic extension, with $z>M$ for small positive $t$.

The kernel $R_{a,b}$ reproduces evaluation at $(1,1)$ in total degree $n$ on parity $(e,0)$ under the product form. On a monomial $x^j y^{2l}$ of that block, increments with $i>l$ vanish. Those with $i\le l$ have $j\le n-2l\le n-2i$, so the first factor reproduces evaluation exactly and the second factors telescope. Inserting $(1,1)$ into $abR_{a,b}$ gives the right side of (1), since $c_{2i}-c_{2i-2}=4i+1$. This proves the normalization, and the corner subtraction proves annihilation. Other parities vanish by symmetry.

The $i=0$ term in $q$ is a scalar multiple of $D_n$. If $q_{\mathrm{rest}}$ is the sum of the other terms, then

$$
q=q_{\mathrm{rest}} + (1-q_{\mathrm{rest}}(1,1))D_n/M .
$$

This identity removes the apparent pole at zero, where $q_{\mathrm{rest}}=0$. The checker uses this expression. $\square$

**Lemma 3.** The following polynomial $B$ of degree at most $n+1$ satisfies $L(Bh)=0$ for $h\in\mathbb P^{n-1}$.

* For $e=0$, take $B=F_{n+1}(b,y)-yF_n(a,x)$.
* For $e=1$, let $R'(x,y)=R_{b,a}(y,x)$ and take

$$
B=(1-abR'(1,1))F_{n+1}(b,y)+ab\thinspace yR'(x,y).
$$

*Proof.* In the even case the terms integrate to zero separately under the product form by orthogonality. Their corner values cancel. In the odd case $R'$ reproduces evaluation on parity $(0,1)$. Only even-even $h$ need be considered. Apply reproduction to $yh$ to obtain product integral $ab h(1,1)$ for $Bh$, canceled by the corner term since $B(1,1)=1$. The formula for $R'$ in the checker takes the increments in $y$ instead of $x$. Either expansion sums the same products of two increments over the index triangle. Its denominators are positive at $t=0$ since the first variable has degree at most $n-1$. Thus $B$ is analytic there too. $\square$

## 2. A continuation test with one node per reflection orbit

Use coordinates $U=2x^2-1$, $V=2y^2-1$. Define the polynomial functional $\ell(h)=L(h(U,V))$ and set

$$
f(U,V)=x^e q(x,y),\qquad g(U,V)=y^{1-e}B(x,y),
\qquad r=d+e,\quad s=d+1 .
$$

Both right sides are even in each variable. Thus $\deg f\le r$, $\deg g\le s$, $r+s=n+1$. Lemmas 2 and 3 imply

$$
\ell(f\mathbb P^{n-r})=\ell(g\mathbb P^{n-s})=0 .
$$

Indeed the original multipliers have degrees at most $e+2(n-r)=n$ and $1-e+2(n-s)=n-1$. When $e=1$, $f$ has the factor $U+1$. When $e=0$, $g$ has the factor $V+1$. We call this one side the fixed side.

For a candidate node $(S,T)$ put

$$
H(S,T)=\ell_{U,V}\left(\det
\begin{pmatrix}
\dfrac{f(U,V)-f(S,V)}{U-S}&\dfrac{f(S,V)-f(S,T)}{V-T}\\
\dfrac{g(U,V)-g(S,V)}{U-S}&\dfrac{g(S,V)-g(S,T)}{V-T}
\end{pmatrix}\right).
$$

These divided differences are polynomials. Before integration the determinant has total degree at most $r+s-2=n-1$ in all four arguments.

**Proposition 4.** Suppose for each $0<t<1$ the following conditions hold.

1. There is no common zero of $f,g,H$ on $[-1,1]^2$.
2. The polynomials $f,g$ have no common zero on any of the three sides other than the fixed side.

Then $\ell$ has a positive rule through degree $n$ with $rs$ distinct simple common zeros of $f,g$ in the square. Its lift gives the cubature in Theorem 1.

*Proof.* At two different common zeros $(U,V),(S,T)$ the matrix in the determinant kills the nonzero vector $(U-S,V-T)$ by telescoping. At equal common zeros its determinant is the Jacobian $J=f_U g_V-f_V g_U$. Thus any rule supported on distinct common zeros and exact through degree $n$ has

$$
H(P)=w_P J(P) \tag{3}
$$

at each of its nodes $P$, and $H=0$ at any other common zero.

At $t=0$, take the product of the $n$ interior Gauss–Lobatto points in $x$ and the $n+1$ Gauss points in $y$. In fact $q=D_n/M$ and $B=P_{n+1}(y)$ on every vertical line where $q=0$, since $F_n(1/M,x)=D_n(x)/M$.

Here are the needed quadrature facts. The Gauss nodes are the zeros of $P_{n+1}$. They are simple and interior, since otherwise the product of the factors at all sign changes in the open interval would contradict orthogonality through degree $n$. The full Lobatto rule adds the two endpoints to the $n$ zeros of $P_{n+1}'$, which are distinct and interior by Rolle's theorem. For each rule integrate the interpolant at the nodes. Both rules are exact through degree $2n+1$ by division by the corresponding nodal polynomial. The Gauss quotient has degree at most $n$ and orthogonality applies directly. The Lobatto quotient $h$ has degree at most $n-1$ and

$$
I\big((1-x^2)P_{n+1}'h\big)=-I\big(P_{n+1}((1-x^2)h)'\big)=0.
$$

Testing squares of cardinal polynomials gives positive Gauss weights. For each interior Lobatto node use the square of its cardinal polynomial on the interior nodes times $1-x^2$, of degree at most $2n$. The two endpoint weights are equal by symmetry. Their total is $1/M$ by testing $(D_n/M)^2$ and using the reproducing identity for $D_n$. Removing them gives $\mu_a$.

Combine weights by reflection orbits. There are $r$ distinct squared abscissas and $s$ distinct squared ordinates. The simple roots away from the axes stay simple after changing variables. At an axis, multiplication of a simple odd root by its coordinate gives a simple root in the square of that coordinate. The Jacobians are nonzero because initially $f$ is univariate and the restrictions of $g$ to its root lines have these simple roots.

Continue these $rs$ nodes analytically from zero. A node on the fixed side must stay there while simple. For example, if $f=(U+1)f_0$ at a point on $U=-1$, simplicity forces $f_0\ne0$, so all nearby zeros of $f$ stay on that side. The same argument applies to $g$ for the other parity.

To see exactness near zero, the subspaces $f\mathbb P^{n-r}$ and $g\mathbb P^{n-s}$ are independent at zero. There $f,g$ are coprime by the root-line restrictions and their degrees are $r,s$. A common nonzero multiple would have degree at least $n+1$. The independence persists locally by a nonzero minor. Their combined codimension in $\mathbb P^n$ is

$$
\binom{n+2}{2}-\binom{n-r+2}{2}-\binom{n-s+2}{2}=rs.
$$

The evaluations at the simple common zeros are independent because the divided-difference determinants divided by the corresponding Jacobians interpolate the individual nodes. They therefore span the dual of this quotient. This gives the rule with weights (3), initially positive. The moment identities persist by analyticity while the nodes stay simple and distinct.

If positive continuation stopped before 1, take simultaneous subsequential limits of all labeled nodes and weights there. This is possible by compactness and the bound $0<w_P\le\ell(1)\le1$. Each limiting point solves $f=g=0$, and (3) holds at the limit for each label. Condition 1 forces a positive limiting weight and a nonzero Jacobian. Local uniqueness excludes coinciding labels. Condition 2 excludes the three forbidden sides. A branch off the fixed side cannot reach it at a simple root, by the local factor argument above. The implicit function theorem now continues all labels, a contradiction.

Finally split each weight equally among the distinct preimages under the squaring map. The number of lifted points remains $n(n+1)$ since membership in an axis is unchanged. Averaging any test of degree $k$ over these signs leaves a polynomial in $U,V$ of degree at most $n$. Thus the rule represents $L$ through degree $k$. Since $L(q^2)=0$ with $q(1,1)=1$, the infimum is attained at $q^2$ and equals $1/[(1+|\theta|)z]$. $\square$

## 3. Excluding common zeros without tracking roots

Use the Chebyshev basis $T_i(\cos u)=\cos(iu)$. For each parameter interval map $-1\le h\le1$ affinely to that interval. The certificate seeks polynomials $A_1,A_2,A_3$ in $h,U,V$ satisfying

$$
\left|1-A_1 f-A_2 g-A_3 H\right|<1 \tag{4}
$$

everywhere in this three-dimensional box. At a common zero the absolute value would be 1. On the two sides $U=1,V=1$, and also $U=-1$ for even $n$, we seek the same inequality with the edge restrictions of $f,g$ only. This is a sufficient condition. Failure to find such multipliers would not imply failure of the conjecture.

The proposed products in (4) have spatial degree at most $2n-2$. For the edge tests use the sum of the two univariate degree bounds minus 1. These are search choices. The final inequality follows by direct multiplication. Expand in $h^l T_i(U)T_j(V)$. Each basis function has absolute value at most 1. Thus even the sum of absolute coefficient errors is a valid bound.

### The one edge with a vanishing endpoint factor

When $n$ is odd the forbidden side $V=-1$ needs a separate test. Here

$$
g(U,-1)=(1-abR'(1,1))F_{n+1}(b,0),\qquad
F_{n+1}(b,0)=(1-bM)P_{n+1}(0)\ne0.
$$

The second formula follows from $D_j(0)=(j+1)P_j(0)$ for even $j$. As $t$ tends to 1, the first factor tends to zero by (1) and symmetry. Since $f(-1,-1)=0$ in odd half-degree, no bounded multipliers could give a uniform error strictly below 1 up to this corner. We cancel that zero before bounding the expression.

Write $J_i=c_{n-2i}$, $D_i^\ast=c_{2i}$, $E_i^\ast=c_{2i-2}$. By the kernel sum,

$$
R_{a,b}(1,1)=
\sum_{i=0}^d \frac{(4i+1)J_i}{(1-aJ_i)(1-bD_i^\ast)(1-bE_i^\ast)} .
$$

Also $R'(1,1)=R_{b,a}(1,1)$. By (1), the first factor in $g(U,-1)$ equals $ab(R_{a,b}(1,1)-R_{b,a}(1,1))$. Since $a>b$, it suffices to prove positivity of

$$
\begin{aligned}
&\frac{(1-aM)(1-bM)}{a-b}
\big(R_{a,b}(1,1)-R_{b,a}(1,1)\big) \\
&=\sum_{i=0}^d (4i+1)J_i
\big[J_i-D_i^\ast-E_i^\ast+(a+b-abJ_i)D_i^\ast E_i^\ast\big]
\prod_{w\in\lbrace a,b\rbrace }
\frac{1-wM}{(1-wJ_i)(1-wD_i^\ast)(1-wE_i^\ast)}.
\end{aligned}
$$

The identity follows by putting the two summands for each $i$ over a common denominator. Cancel $(1-wM)/(1-wJ_0)=1$ before evaluation. The function `compare_blocks` checks strict positivity of this regular expression on each odd interval.

## 4. How the checker certifies an interval

**Parameter arithmetic.** Write $\Lambda=2^{80}$ for the scale named `S` in the code. Each `Model` with integer vector $v=(v_0,\ldots,v_9)$ and integer radius $R\ge0$ represents a function

$$
\Lambda^{-1}\sum_{l=0}^9 v_l h^l + \varepsilon(h),
\qquad |\varepsilon(h)|\le R/\Lambda.
$$

All norms below are sums of absolute coefficients. For two such models $(v,R),(w,Q)$, multiply the polynomials by convolution. At scale $\Lambda^2$ the error is at most $(\Vert v\Vert _1+R)Q+R\Vert w\Vert _1$, plus the norm of the terms discarded above degree 9. Return to scale $\Lambda$ with one extra unit per rounded coefficient and one for rounding the error bound. For division the checker first proves a positive lower bound $(2v_0-\Vert v\Vert _1-R)/\Lambda$ on the denominator $p$. It proposes a polynomial $b_0$ and bounds $|1/p-b_0|$ by dividing a certified bound on $|1-pb_0|$ by that lower bound.

**Enclosing the root in (1).** The function `secular` proposes a dyadic polynomial $p(h)$ by interpolating approximate roots. It checks positivity of all denominators in (2) at $p$, including $1-T(t,p)$. Each summand of $T$ decreases in its second variable where the denominators are positive, so $\Phi(t,\cdot)$ is nonincreasing between $p$ and the true root $z$. Both endpoints are in that domain by the checks and (1). In particular,

$$
|p-z|\le |p-\Phi(t,p)|.
$$

The model bound on this last residual gives a rigorous enclosure without requiring an error estimate for the interpolation. This applies to every $0<t<1$ in the interval including those arbitrarily close to either endpoint.

**Spatial polynomial operations.** To convert Legendre polynomials to Chebyshev form, the coefficient of $T_r(x)$ in $P_j(x)$ for $0\le r\le j$ with $j-r$ even is

$$
\frac{1+\mathbf1_{r>0}}{4^j}
\binom{j-r}{(j-r)/2}\binom{j+r}{(j+r)/2}.
$$

All other coefficients vanish. This follows by expanding the two factors $(1-w e^{\pm iu})^{-1/2}$ in the Legendre generating function at $x=\cos u$ and grouping frequencies $\pm r$. For odd $j$, `P` includes multiplication by $x$ using $2x T_r=T_{r+1}+T_{r-1}$. In both parities use $T_{2i}(x)=T_i(U)$. Thus each odd univariate factor already includes its required coordinate in $f$ or $g$.

The divided differences used by `div` satisfy

$$
\frac{T_i(U)-T_i(S)}{U-S}
=\sum_{\substack{p,q\ge0,\ p+q\le i-1\\
i-1-p-q\ \mathrm{even}}}
(1+\mathbf1_{p>0})(1+\mathbf1_{q>0})T_p(U)T_q(S).
$$

Indeed summing the left side against $w^i$ gives $w(1-w^2)/[(1-2Uw+w^2)(1-2Sw+w^2)]$. The right side has the same series by $1+2\sum_{p\ge1}T_p(U)w^p=(1-w^2)/(1-2Uw+w^2)$. Integration uses

$$
I(T_i(U))=\frac1{1-4i^2},\qquad E(T_i(U))=1,\qquad
2T_i T_j=T_{i+j}+T_{|i-j|}.
$$

The first identity follows by substituting $x=\cos u$ in the integral of $T_{2i}(x)$. The function `bez(f,g,a,b)` integrates the first product in the determinant for $H$, using $(I-aE)\otimes I-bI\otimes E$. Subtracting `bez(g,f,a,b)` completes it.

**The final error test.** The routine `propose` forms the coefficient matrix of polynomial multiplication as a power series in $h$. It uses a numerical pseudoinverse of the constant term to solve successively for the ten multiplier coefficients. It rounds them to dyadic numbers. No rank or accuracy assertion about this solve enters the proof.

For every pair consisting of an input coefficient $(v,R)$ and a multiplier coefficient $(w,0)$, `check_identity` accumulates the full degree-18 convolution into each of the four terms of the Chebyshev product, counting repetitions. Its working scale is $4\Lambda^2$. It subtracts $4\Lambda^2$ from the constant coefficient and sums absolute values of all residual coefficients. Each pair contributes a further error at most $4R\Vert w\Vert _1$ at this scale. The program requires the combined bound to be strictly below $(19/20)4\Lambda^2$. This proves (4) and the stated edge inequalities.

## 5. Reproduction and scope

Use Python 3.10 or newer with NumPy. The recorded run used Python 3.13.5 and NumPy 2.5.5. Run the following in the directory containing [the checker](check_continuous.py).

~~~sh
python3 -B check_continuous.py
~~~

The checker prints one passing line for each $n$ from 4 to 16 and finishes with

~~~text
PASS 101 intervals, every identity error below 19/20.
~~~

For each $n$, `PARTITIONS` lists successive widths as exponents $m$ meaning $2^{-m}$. The checker starts at 0, advances each left endpoint to the preceding right endpoint, and requires the final endpoint to equal 1. Input endpoints and subdivisions use exact integers. The checked inequalities establish both conditions in Proposition 4 for the full open interval. This proves Theorem 1.

The method tests a particular auxiliary polynomial. The [half-degree 74 obstruction](../axis-even/axis.md) explains why one cannot simply assert that the same choice works at every degree. A different choice satisfying the annihilation and starting conditions can be tested by the same procedure.
