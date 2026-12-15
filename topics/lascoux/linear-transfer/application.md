# Strict interlacing for commuting swaps below the longest permutation

**Written application.** The coefficient transfer theorem supplies one step of the proof. The permutation identities and the passage to real zeros are mathematical arguments on this page. There is no end-to-end Lean or Rocq claim for this application.

## Statement and conventions

Let $\rho=(n-1,n-2,\ldots,0)$, let $w_0$ reverse $1,\ldots,n$, and put $s_j=(j,j+1)$. For a reduced word $\sigma=s_{i_1}\cdots s_{i_d}$ define

$$
\pi_j f=\frac{x_j f-x_{j+1}s_jf}{x_j-x_{j+1}},
\qquad
P_\sigma(k)=(\pi_{i_1}\cdots\pi_{i_d}x^{k\rho})(1,\ldots,1).
$$

Here $s_j$ interchanges variables and the rightmost operator acts first. Write $H_\sigma(t)$ for the numerator of $\sum_{k\ge0}P_\sigma(k)t^k$ in lowest terms with denominator normalized at zero. This follows [Gao, Liu, Yang and Zhao](https://doi.org/10.48550/arXiv.2608.15100), [v1, Sections 1 and 2, pp. 2–3 and 6](https://arxiv.org/pdf/2608.15100v1#page=6).

**Theorem.** Let $J\subseteq\lbrace1,\ldots,n-1\rbrace$ have no two consecutive elements. Fix $i\in J$ and put $R=J\setminus\lbrace i\rbrace$. Define

$$
w=w_0\prod_{j\in J}s_j,\qquad
v=w_0\prod_{j\in R}s_j=s_{n-i}w,\qquad
D=\binom n2-|R|.
$$

For $n\ge3$, $H_v$ has $D-1$ simple negative zeros. The zeros of $H_w$ are simple and consist of exactly one in each open interval between consecutive zeros of $H_v$. When $n=2$ both numerators equal one.

The swaps within each product commute. Right multiplication swaps positions, so each listed swap removes one inversion of $w_0$. Thus $\ell(w)=D-1$ and $\ell(v)=D$. Conjugation by $w_0$ sends $s_i$ to $s_{n-i}$, making the displayed step a **left** weak cover. It exchanges values $n-i,n-i+1$. These covers give an unbounded family in [Alexandersson's surviving question](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#keyHStarRealRootedConjecture).

## A finite difference formula

Define a linear functional on Laurent monomials by

$$
L(x^\mu)=\prod_{1\le a\lt b\le n}
\frac{\mu_a-\mu_b+b-a}{b-a}.
$$

We need two identities. First, if $h$ is symmetric in $x_j,x_{j+1}$, then $L(x_{j+1}h)=0$. On replacing a monomial of $h$ by its swap, the shifted exponents of $x_{j+1}h$ obtained by adding $\rho$ simply interchange at these positions. The Vandermonde product changes sign. Now

$$
(\pi_j f)g-f(\pi_j g)
=x_{j+1}\frac{f\cdot(s_jg)-(s_jf)\cdot g}{x_j-x_{j+1}}.
$$

The quotient is a symmetric Laurent polynomial in this pair. Hence $L((\pi_j f)g)=L(f(\pi_j g))$.

Second, put $Q=\prod_{a=1}^n(1-x_a^{-1})^{n-a}$. Then $L(Q f)=f(1,\ldots,1)$. Indeed for $f=x^\mu$ the left side applies the backward differences in $\mu_a$ of orders $n-a$ to the product defining $L(x^\mu)$. Their total order equals its total degree $\binom n2$. Only $\prod_a\mu_a^{n-a}$ survives. Its coefficient in the numerator is one, by the leading monomial of the Vandermonde. Differencing gives $\prod_a(n-a)!=\prod_{a\lt b}(b-a)$, exactly the denominator. Applying the two identities in turn yields

$$
P_\sigma(k)=L\bigl(x^{k\rho}\pi_{\sigma^{-1}}Q\bigr).
$$

To evaluate the last factor, use the variables $y_a=x_a^{-1}$. The operator becomes

$$
\pi_j f=\frac{y_{j+1}f-y_js_jf}{y_{j+1}-y_j}.
$$

These are the operators in [Knutson and Miller, *Subword complexes in Coxeter groups*](https://doi.org/10.1016/S0001-8708(03)00142-7), [Example 3.2](https://arxiv.org/pdf/math/0309259#page=5) and [Definition 5.2](https://arxiv.org/pdf/math/0309259#page=10). In their convention $Q$ is the top single Grothendieck polynomial. In $\pi_{\sigma^{-1}}Q$ the operators act in the order of a reduced word for $\sigma$. Each corresponding right multiplication decreases the length starting from $w_0$. Their recursion therefore gives the polynomial indexed by $w_0\sigma$.

For $\sigma=w_0\prod_{j\in U}s_j$ with $U\subseteq J$, [Corollary 5.4, single formula](https://arxiv.org/pdf/math/0309259#page=11) gives

$$
\pi_{\sigma^{-1}}Q
=\prod_{j\in U}\left(1-\prod_{a=1}^j y_a\right).
$$

Here are the details of the specialization. The formula sums over subwords with Demazure product $\prod_{j\in U}s_j$, giving a selected tile in row $a$ the factor $1-y_a$ and a subword of size $h$ the sign $(-1)^{h-|U|}$. In a Demazure product started at the identity, each right step swaps an increasing adjacent pair or leaves a descent unchanged. The set of inverted **value pairs** thus grows by inclusion. The target inverts only the disjoint pairs $(j,j+1)$ for $j\in U$. Inductively the only possible swaps are at those positions, since the pairs are disjoint, and the ignored descents are also there. Conversely, any nonempty selection of occurrences of each required generator and no others works. In the square word of Example 5.1, $s_j$ occurs once in each row $1,\ldots,j$. Summing the signed nonempty selections of that generator gives the displayed factor.

Write

$$
V(X)=\prod_{1\le a\lt b\le n}\frac{X_a+\cdots+X_{b-1}}{b-a}.
$$

Multiplication by $\prod_{a=1}^j y_a$ lowers the first $j$ exponents by one. In the shifted gaps $\mu_j-\mu_{j+1}+1$ of the Vandermonde this lowers just the gap indexed by $j$. Hence $P_\sigma(k)$ is the mixed difference of $V$ in coordinates $j\in U$, taking in each coordinate the value at $k+1$ minus the value at $k$, with all other coordinates fixed at $k+1$.

## Applying the coefficient theorem

Remove the singleton factors $X_j$ for $j\in R$ from $V$. The resulting product $F$ has $D$ linear factors. Replace each $X_j$ outside $J$ by $u$. Keep $X_i$ distinguished and transform the other marked variables $X_j$ for $j\in R$ linearly on monomials by

$$
X_j^m\longmapsto \sum_{a=0}^m u^{m-a}z^a .
$$

Write $A(u,z)$ and $B(u,z)$ for the transformed products when the distinguished label is assigned $u$ and $z$ respectively. These polynomials are homogeneous of degree $D$. The identity

$$
u^{m+1}-z^{m+1}=(u-z)\sum_{a=0}^m u^{m-a}z^a
$$

accounts for each removed singleton as $u-z=1$ at $(u,z)=(k+1,k)$. Thus

$$
P_v(k)=A(k+1,k),\qquad
P_w(k)=A(k+1,k)-B(k+1,k).
$$

The mixed difference description with $U=J$ likewise writes $P_w(k)$ as the evaluation of a nonzero homogeneous polynomial of degree $D-1$ with nonnegative coefficients, removing the extra singleton $X_i$ first. Both degrees in $k$ are exact because the corresponding leading coefficients are the values at $(1,1)$ and are positive. The two series therefore have pole orders $D+1$ and $D$ at one, respectively. This also follows by expanding a degree $d$ polynomial in the basis $\binom{k}{j}$, whose series are $t^j/(1-t)^{j+1}$.

Put $A_j=[z^j]A(1,z)$ and $B_j=[z^j]B(1,z)$. Apply the coefficient theorem with all labels in $J$ initially free and all other labels low. Pin $i$ low for $A$ and high for $B$. One may first clear the common denominator $\prod_{a\lt b}(b-a)$ and work with natural-number weights. The low-to-high comparison gives

$$
A_jB_l-A_lB_j\ge0\qquad(0\le j\lt l\le D).
$$

For $n\ge3$, at least one index lies outside $J$, so its singleton contributes $u$ in both polynomials. Hence $A_D=B_D=0$. We have $A_0\gt0$ by taking the pure power of $u$ in each transformed monomial, while the distinguished singleton makes $B_0=0$. Also $A(1,1)=B(1,1)\gt0$. In particular at least one of the displayed minors is strictly positive.

## Ordered Eulerian basis

For $0\le j\le d$ set

$$
E_{d,j}(t)=(1-t)^{d+1}\sum_{k\ge0} k^j(k+1)^{d-j}t^k,
$$

where zero to the zeroth power is one. We prove the strict signs needed below directly. For $d\ge2$ and $0\le j\le d-2$ let $p=E_{d-1,j}$. For $a=0,1$, multiplication of the summand by $k+a$ gives

$$
M_a=(a+(d-a)t)p+t(1-t)p',\qquad
M_1=E_{d,j},\qquad M_0=E_{d,j+1}.
$$

All $E_{d,j}(1)=d!$ by this recurrence and $E_{d,d}=tE_{d,0}$ for $d\ge1$ by shifting the series index.

We claim that for $j\lt d$, $E_{d,j}$ has degree $d-1$, positive leading coefficient and simple nonpositive roots, with a zero at the origin exactly when $j\gt0$. Start with $E_{1,0}=1$. By induction write $p=t^e h$ where $e$ is one if $j\gt0$ and zero otherwise. Then $h(0)\gt0$, and $h$ has $m=d-2-e$ simple negative roots. We have

$$
U_a=M_a/t^e=(a+e+(d-a-e)t)h+t(1-t)h'.
$$

The degree is $m+1$, with leading coefficient $(2-a)$ times that of $h$. At each root $r$ of $h$, $U_1(r)$ has sign opposite to $h'(r)$. Together with $U_1(0)\gt0$ and its sign at negative infinity, this places a root of $U_1$ in each interval cut out by the roots of $h$ on the negative axis, including the outer intervals. This works for constant $h$ as well. Let these $m+1$ roots be $a_1\gt\cdots\gt a_{m+1}$. Then

$$
U_0(a_q)=-(1-a_q)h(a_q)
$$

has sign $(-1)^q$. Since $U_0(0)=e h(0)$, $U_0$ has one root in $(a_1,0]$ and one in each consecutive open gap. This proves the claim and shows that each indexed root, listed from largest to smallest, moves strictly right from $E_{d,j}$ to $E_{d,j+1}$ except for a shared zero.

For nonconsecutive indices we must also exclude a shift across a whole gap. The recurrence gives $t^d E_{d,j}(1/t)=E_{d,d-j}(t)$ by induction starting from $E_{0,0}=1$. Indeed reversing $p$ with exponent $d-1$ and replacing $a$ by $1-a$ gives the reversal of $M_a$ with exponent $d$. This recurrence also holds when $j=d-1$ in its input. Since $E_{d,d}=tE_{d,0}$, the roots of $E_{d,0}$ are closed under reciprocation. The negative roots of $E_{d,1}$ occupy its consecutive open gaps one per gap. Reciprocation gives the same conclusion for $E_{d,d-1}$. Monotonicity now places the negative roots of every intermediate row in those same gaps.

Consequently for $d\ge3$ and $0\le j\lt l\lt d$,

$$
E_{d,j}E_{d,l}'-E_{d,j}'E_{d,l}\gt0\qquad(t\lt0).
$$

Indeed, after cancelling a possible shared $t$, the two polynomials have the same positive degree and positive leading coefficients. Their zeros alternate strictly, with those of the second farther right. The ratio of the second to the first has a constant polynomial part and simple poles with strictly negative residues by this ordering. Its derivative is positive off the poles, and the displayed expression is strictly positive at the poles by the residue signs. Restoring a common factor multiplies this expression by $t^2$.

## From minors to strict interlacing

For $n\ge3$ we have $D\ge3$. Set

$$
f=\sum_{j=0}^{D-1}A_j E_{D,j}=H_v,\qquad
g=\sum_{j=0}^{D-1}B_j E_{D,j},\qquad
H_w=\frac{f-g}{1-t}.
$$

The identities follow by expanding the homogeneous forms in $u,z$ before evaluating. All $E_{D,j}$ with $1\le j\lt D$ take sign $(-1)^q$ at the root numbered $q$ from largest to smallest in $E_{D,0}$. If some such $A_j$ is positive, the same holds for $f$. Since $f(0)=A_0\gt0$, these signs give all $D-1$ roots of $f$ as simple negative roots. If only $A_0$ is positive the conclusion follows directly.

Expanding $fg'-f'g$ over pairs of basis elements gives a sum of the preceding strict expressions multiplied by the corresponding coefficient minors. At least one minor is positive, so $fg'-f'g\gt0$ throughout the negative axis. In particular at each root $r$ of $f$, the sign of $H_w(r)=-g(r)/(1-r)$ equals the sign of $f'(r)$. These signs alternate. Moreover $f(1)=g(1)$ since $A(1,1)=B(1,1)$, so $H_w$ has degree at most $D-2$. Its $D-2$ forced roots in successive open gaps exhaust that degree. At $n=2$ the two dimension polynomials are $1$ and $k+1$, proving the constant case.

## Exact checks

[The checker](check_application.py) compares direct isobaric action against the mixed differences on all 309 interpolation values for 31 permutations through $n=6$. In coordinates $x_i=1+y_i$ an isobaric step can lower total degree by at most one, so terms above the number of remaining steps cannot affect the final constant term. The program also checks all 146 eligible covers for $3\le n\le8$ by signed polynomial remainders and the constant pair at $n=2$. A remainder chain with positive leading coefficients and unit degree drops to a constant certifies strict interlacing by induction. At consecutive zeros of a row the preceding row takes the opposite signs to the next, and the two exterior signs follow from the leading coefficients. Positive coefficients exclude nonnegative roots. [Results](application-checks.json).

With Python 3.10 or newer run in this directory.

~~~sh
python3 -I check_application.py > /tmp/application-checks.json
cmp application-checks.json /tmp/application-checks.json
~~~

## Related results and limits

[Alexandersson's November 17 correction](https://github.com/PerAlexandersson/RealRooted/issues/1396#issuecomment-6962749858) and [December clarification](https://github.com/PerAlexandersson/RealRooted/issues/1396#issuecomment-7307647170) distinguish the open left-cover question from failed right and strong Bruhat variants. [Gao, Liu, Yang and Zhao, v1, Section 6, p. 23](https://arxiv.org/pdf/2608.15100v1#page=23) give Conjecture 6.3 for real-rootedness at all shapes and the stronger Bruhat Conjecture 6.4, along with positive results for parking-function families. The [small-block report of November 28](https://isitsolved.com/journal/2611.00218/lascoux-series-real-rootedness-on-small-blocks-and) treats real-rootedness for direct sums and a strong Bruhat obstruction. [A separate project](https://github.com/1337isnot1337/solved-conjectures/issues/173) concerns arbitrary-shape real-rootedness.

On December 14, 2026 US Central, searches included “Lascoux series left weak cover interlacing”, “staircase key polynomials longest permutation Bruhat left weak”, “Alexandersson 1396”, “Gao 2608.15100”, [GitHub issues](https://github.com/search?q=%22Lascoux%22+%22interlacing%22+in%3Abody&type=issues) and [indexed X posts](https://x.com/search?q=%22Lascoux%20series%22%20%22left%20weak%22) including searches restricted to x.com and twitter.com. No general left-cover proof or matching commuting-swap theorem was located. Limited indexing, particularly of X, precludes a definitive priority claim. The argument above requires the commuting product in the subword formula. Arbitrary left covers remain open here.
