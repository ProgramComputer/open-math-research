# A two-term change restores positivity at the obstructed parameter

Partial result for [Cui, Ding and Wu's Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20), 26 December 2026 UTC. See the [independent review and second calculation](review.md). No Lean or Rocq verification.

**Theorem 1.** For $n=74$, $k=2n$ or $2n+1$ and

$$
t=\frac{999999937}{10^9},\qquad |\theta|=\frac{1-t}{1+t}=\frac{63}{1999999937},
$$

a square attains the optimum over nonnegative polynomials. There is a residual rule with 5,550 distinct interior nodes and every weight greater than $10^{-6}$ in the normalization $L=C-aX-bY$ of [the continuation argument](../path.md).

This is the exact parameter where [the auxiliary polynomial in that argument forces a negative weight](../axis-even/axis.md). We change only the auxiliary polynomial. Both the original moment problem and its maximizing square root stay fixed. The construction below permits a continuous range of changes in every even half degree. Its positive weights are certified here at the single stated parameter. No assertion of general positivity follows.

## 1. Restoring one degree of freedom

Use the notation $P_i,D_i,c_i,F_i,\mu_h,q,z,a,b$ from [Sections 1–2 of the continuation argument](../path.md). First allow any even $n\ge4$ and $0<t\le1$. Write

$$
\begin{aligned}
B_e(x,y)&=F_{n+1}(b,y)-(1-e)yF_n(a,x)-e F_{n-2}(a,x) F_3(b,y),\\
&\hspace{12mm}0\le e<1 .
\end{aligned}
$$

**Lemma 2.** We have $L(B_e h)=0$ whenever $\deg h\le n-1$. All real common zeros of $B_e,q$ in the square are interior.

**Proof.** Every summand has product degree $n+1$ with each factor orthogonal under its corresponding $\mu$ to all lower degrees. Every test monomial has lower degree in at least one variable. Also $B_e$ vanishes at the four corners, proving annihilation under $L=\mu_a\otimes\mu_b-abE\otimes E$. The [angular result](../angular.md) excludes the two vertical sides. For $|x|<1$, we have $F_n(a,x)<1$ and $F_{n-2}(a,x)\le1$ by their convex Legendre expansions. Thus $B_e(x,1)>0$ and $B_e(x,-1)<0$.

Here is why the term with index 3 is useful. For an even polynomial $p(x)$ let

$$
T_s(p)=\int\frac{p(x)-p(s)}{x-s}\thinspace d\mu_a(x).
$$

At $q(s,0)=0$ put $p(x)=q(x,0)$ and $G_j(y)=F_j(b,y)/y$ for odd $j$. Repeating the [axis determinant calculation](../axis-even/axis.md#1-the-determinant-on-the-axis) with $B_e$ gives

$$
W_e(s,0)=\mu_b(G_{n+1})T_s(p)-
e\mu_b(G_3)T_s(p F_{n-2}(a,\cdot)).
$$

Indeed the term with $F_n(a,x)$ is orthogonal to the divided difference of $p$. In the remaining correction, division by $x-s$ leaves only coefficients of degree at least $n-2$ relevant to integration against $F_{n-2}$. More precisely,

$$
T_s(p F_{n-2}(a,\cdot))
=s[x^n]p\thinspace \mu_a(x^{n-2}F_{n-2}(a,x)).
$$

To see this, divide $p$ alone by $x-s$ using $p(s)=0$. The leading odd monomial is killed by parity. The next monomial has coefficient $s[x^n]p$. All lower terms vanish by orthogonality. Thus we can shift the axis test by a linear term in $s$, without changing any of the required moments. The certificate uses $e=1/(2n)$.


## 2. Exactness from the node count

**Lemma 3.** Suppose $q,B_e$ have $n(n+1)$ distinct simple real common zeros. Write $J_e=q_x (B_e)_y-q_y (B_e)_x$ and let $W_e$ be the integrated determinant from [Theorem 1 of the continuation argument](../path.md) with $B_e$ in place of $B$. Then evaluation at these zeros with weights $W_e/J_e$ represents $L$ through degree $2n$. If the node set is invariant under the two coordinate reflections, the rule is exact through degree $2n+1$ as well.

**Proof.** At each such zero the divided-difference determinant divided by its Jacobian is 1 at that zero and zero at all the others by telescoping. Since its degree is at most $2n-1$, these point evaluations are independent already on $\mathbb P^{2n}$.

To check that there is no missing equation, remove any greatest common divisor of $q,B_e$, of degree $j$ say. It cannot vanish at a simple intersection, since the gradients of both products there would be proportional. The remaining factors have degrees $l=n-j$, $h=n+1-j$. Their multiples of degree at most $2n$ span a space of codimension $lh$. Indeed the intersection of the two spaces consists exactly of multiples of the product, by coprimality. With $N(d)=\binom{d+2}{2}$ for $d\ge0$ and zero otherwise, the codimension is

$$
N(2n)-N(2n-l)-N(2n-h)+N(2n-l-h)=lh.
$$

Thus $n(n+1)\le lh$, giving $j=0$. The original multiples are annihilated by $L$ by Lemma 2 and the maximizing condition on $q$. The point evaluations form a basis of the annihilator by dimension. Evaluating on the cardinal polynomials gives the claimed weights. Reflection invariance of $L$ implies invariance of these unique weights on a reflection-invariant node set. All additional monomials of degree $2n+1$ integrate to zero by parity.


## 3. Evaluating the weights using only univariate recurrences

We give the details because the sign of a very small weight can depend on cancellations. At a common zero $(s,r)$ use $U$ for the linear functional $T_s$ above, now allowing either parity. Define $V$ with $r,\mu_b$ in place of $s,\mu_a$. Write $q_s(y)=q(s,y)$, $K(y)=U_x q(x,y)$ and express the auxiliary polynomial as

$$
B_e(x,y)=g(y)+\sum_{i\in\lbrace 1,3\rbrace} f_i(x) g_i(y)
$$

where $g=F_{n+1}(b,\cdot)$, $g_i=F_i(b,\cdot)$, $f_1=-(1-e)F_n(a,\cdot)$ and $f_3=-eF_{n-2}(a,\cdot)$. Put $A_i(p)=\mu_b(p\thinspace \Delta_r g_i)$, where $\Delta_r$ takes the divided difference in $y$.

**Lemma 4.** The integrated determinant equals

$$
\begin{aligned}
W_e(s,r)={}&K(r)V(g)-g(r)V(K)\\
&+\sum_{i\in\lbrace 1,3\rbrace}\big[f_i(s) A_i(K)-U(f_i) A_i(q_s)\big]\\
&-\left(\sum_{i\in\lbrace 1,3\rbrace}U(f_i)g_i(r)\right)V(q_s)
-\frac{ab s B_e(s,1)}{(1-s^2)(1-r^2)} .
\end{aligned}
$$

**Proof.** For the product part integrate first in $x$. This gives

$$
\mu_b\left(K\Delta_r B_e(s,\cdot)-
\left(\sum_{i\in\lbrace 1,3\rbrace}U(f_i)g_i\right)\Delta_r q_s\right).
$$

The identity $K\Delta_r g=K(r)\Delta_r g+(g-g(r))\Delta_r K$ and orthogonality of $g$ to $\Delta_r K$ give the first line. For the lower terms use $q_s(r)=0$, hence $g_i\Delta_r q_s=q_s\Delta_r g_i+g_i(r)\Delta_r q_s$. At the four corners the determinant reduces to $B_e(s,y)/[(x-s)(y-r)]$, since $q=1$ and $B_e=0$ there. Its corner average is the stated correction before multiplication by $-ab$. This proves the formula.


**Implementation.** The [endpoint-kernel calculation](../axis-even/axis.md#2-computing-the-axis-polynomial) gives $z$ as the unique solution of the decreasing scalar equation there, and

$$
q(x,y)=\sum_{i=0,2,\dots,n}
\frac{ab(2i+1) F_i(a,x)D_{n-i}(y)}
{(1-ac_i)(1-ac_{i-2})(1-bc_{n-i})}.
$$

This follows by subtracting the two successive endpoint kernels in $x$. In the [checker](verify.py), `level` bisects using exact rational signs for $z$, `params` constructs the coefficients, and `moment` evaluates the expressions above. The sums labeled `Q` take a pair of arrays of functionals applied to $F_i,D_j$ respectively.

For even $j$, reproduction gives $A_1(D_j)=1-bc_j$. With $h=5(1-3b)/2$, we have $g_3(y)=hy^3+(1-h)y$, so

$$
A_3(D_j)=h\mu_b(y^2 D_j)+(1-h+hr^2)A_1(D_j).
$$

The first moment on the right is $1-bc_j$ for $j\ge2$ and $1/3-b$ for $j=0$. For Legendre values and derivatives the script uses the three-term recurrence and $(1-x^2)P_i'=i(P_{i-1}-xP_i)$. For $U(P_i)$ it uses the [same recurrence as the axis calculation](../axis-even/axis.md#3-exact-certificate), subtracting the endpoint average times $a$. The average for even $i$ is $s(1-P_i(s))/(1-s^2)$, and for odd $i$ it is $(1-sP_i(s))/(1-s^2)$. The functionals $V$ are computed in the same way.

## 4. Certifying all intersections

Use Python 3.10 or later with its standard library. From this directory run

~~~sh
python3 -B verify.py
~~~

This uses [the integer pairs](centers.txt) divided by $2^{208}$ as proposed centers. No accuracy assumption on the proposals enters the proof. To generate new proposals separately, run `python3 -B seeds.py > alternative.txt`. This [optional search](seeds.py) uses ordinary trigonometric starting points and decimal Newton iteration. Any change requires rerunning the verifier on the resulting file.


Let $P=(q,B_e)$ and let $p$ denote a proposed center. Take the closed square of radius $2^{-168}$ in the maximum norm about $p$. The script encloses all values of the Jacobian matrix on this square in one interval matrix $\mathcal A$. It encloses $P(p)$ at the center alone. All bounds use integer endpoints in units $2^{-384}$. Products use the outer two of the four endpoint products with outward rounding. Reciprocation requires a fixed nonzero sign and reverses endpoints with outward rounding.

In each square `check` verifies that every matrix $A\in\mathcal A$ is invertible and that both components of $A^{-1}P(p)$ have magnitude strictly below $2^{-168}$. To justify the test define

$$
A(u)=\int_0^1 P'(p+\xi(u-p))\thinspace d\xi .
$$

This matrix lies in $\mathcal A$. The continuous map $u\mapsto p-A(u)^{-1}P(p)$ sends the square into itself. Its Brouwer fixed point solves $P(u)=0$ by integration along the segment. Two different zeros in this square would contradict invertibility of the analogous averaged derivative on the segment joining them. Thus the zero is unique and simple.

The checker confirms that the 1,406 squares are disjoint and inside the cell. Of these, 37 are centered on the positive horizontal axis and the others lie in the open positive quadrant. At an axis center, symmetry and uniqueness force the zero onto the axis. Reflection therefore gives $2\cdot37+4\cdot1369=5550=n(n+1)$ distinct zeros. Lemma 4 is needed only at the exact zeros. The checker encloses its right side on each whole square and verifies both the sign of $W_e J_e$ and the lower bound on $W_e/J_e$.

The run on 26 December 2026 produced

~~~text
PASS 1406 disjoint boxes, 5550 nodes by reflection.
All weights exceed 1/1000000.
~~~

By Lemma 3 the positive rule is exact through degree 149. It proves $L(p)\ge0$ on every nonnegative test in either degree, with equality on $q^2$. This proves Theorem 1.
