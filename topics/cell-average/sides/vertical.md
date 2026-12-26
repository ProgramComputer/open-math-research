# A direct estimate at the vertical sides

Proposed supporting lemma for [Cui, Ding and Wu, Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20), [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726). ProgramComputer with OpenAI Codex, 26 December 2026.

## 1. Why use endpoint kernels?

The [angular proof](../central/angular.md) excludes real zeros even beyond the vertical sides. For the [spatial reduction](../lean/spatial.md) we need only the sides themselves. We give an algebraic estimate using just the optimizer in one parity block. This avoids the comparison of the maxima in different blocks and any trigonometric change of coordinates.

**Theorem 1.** Fix $n>0$ and $0<u<1$. Let $q$ be the normalized block optimizer of [Proposition 3](../lean/spatial.md). For $-1\le y\le1$ we have $q(1,y)>0$. When $n$ is odd, $q(1,y)>1/16$. Consequently no common zero in the spatial test lies on $x=\pm1$.

The coefficients of the normalized endpoint kernels in $q(1,y)$ are positive and sum to one. The issue is how much weight lies on the constant. Two estimates suffice. The other kernels cannot be too negative, and a telescoping majorant limits their combined weight.

Write $P_l$ for the Legendre polynomials, $D_l=P_{l+1}'$, $C_l=(l+1)(l+2)/2$, $r_l=D_l/C_l$ and $M=C_n$.

## 2. How far below zero can an even kernel go?

**Lemma 2.** For $|y|\le1$ we have $r_2(y)\ge-1/4$ and $r_l(y)\ge-1/6$ for even $l\ge4$.

**Proof.** We can restrict to $0\le y\le1$. The two small cases follow from

$$
r_2(y)=(5y^2-1)/4,\qquad r_4(y)+1/6=7(3y^2-1)^2/24.
$$

For $l\ge6$ put $K=l(l+3)$, $v=K(1-y)/2$ and $s(v)=r_l(y)$. The Legendre equation follows here by orthogonality. Indeed $((1-y^2)P_j')'$ pairs to zero with every degree below $j$ by two integrations by parts and has the same leading term as $-j(j+1)P_j$. Differentiate that equation for $j=l+1$ and change variables to obtain

$$
v(1-v/K)s''+2(1-2v/K)s'+s=0,\qquad s(0)=1.
$$

The energy $s^2+v(1-v/K)(s')^2$ has derivative $-3(1-2v/K)(s')^2$. Thus it decreases on $[0,K/2]$. We estimate it at $v=6$ and treat the short interval before that point directly.

Comparing coefficients gives the Taylor terms

$$
p_0=1,\qquad p_{i+1}=-\frac{v(K-i(i+3))}{K(i+1)(i+2)}p_i .
$$

The expansion terminates after $p_l$. Write $U_j=\sum_{i=0}^j p_i$. For $0<v\le6$, the terms in the polynomial and derivative series alternate and decrease in magnitude from $i=2$ onwards. Indeed the ratios are bounded by $6/((i+1)(i+2))$ and $6/(i(i+2))$. Therefore $U_5\le s\le U_6$ and $U'_5\le s'\le U'_6$. The following four rational comparisons hold for $K\ge54$,

$$
U'_6(v)<0,\quad U_5(6)>-3/20,\quad U_6(6)<0,\quad U'_5(6)>-1/40 .
$$

Substitute $K=54+a$, $v=6/(1+b)$ with $a,b\ge0$ in the first comparison and $K=54+a$ in the others. Clearing positive denominators gives polynomials with positive constant and nonnegative coefficients, as checked below. Thus $s$ decreases up to 6 and the energy there is at most $9/400+6/1600<1/36$. This proves the lemma up to $K/2$.

## 3. Transfer from the rate equation

Let $0<d<c<1/M$ be the two coefficients of the side averages from the spatial theorem. Set $T_i(h)=C_i/(1-hC_i)$ for $i\ge0$, and zero for negative indices. The [kernel formula](kernel.md) at $x=1$, after summation by parts, gives

$$
q(1,y)=\sum_{j=0}^{\lfloor n/2\rfloor} w_j r_{2j}(y),\qquad
w_j=cd\thinspace T_{2j}(d)\big(T_{n-2j}(c)-T_{n-2j-2}(c)\big).
$$

All weights are positive and sum to one by $q(1,1)=1$. For $h\ge0$ below the pole and $l\ge0$ the difference $T_l(h)-T_{l-2}(h)$ is $(2l+1)/((1-hC_l)(1-hC_{l-2}))$, taking negative capacities to be zero. Thus the weights increase in each argument. Away from the first and last possible poles we may replace both arguments by $1/M$.

**Odd case.** Put $n=2m-1$ and $i=m-j$. Substituting $1/M$ and canceling factors gives, for $1\le j<m$,

$$
w_j\le\frac{M(4i-1)(2j+1)}{(2i-1)j(4(m+i)^2-1)(m+j+1)} .
$$

Since $2m-i+1=m+j+1$, the [odd telescoping estimate](wall_uniform.md) for this same scalar sum bounds the sum by strictly less than $3/4$ for $m\ge2$. It is zero for $m=1$. Hence $w_0>1/4$. Lemma 2 gives $q(1,y)\ge w_0-(1-w_0)/4>1/16$.

**Even case.** Put $n=2m$ and $i=m-j$. For $1\le j<m$ we similarly obtain

$$
w_j\le A_{ij}=\frac{M(4i+1)(2j+1)}{ij(4(m+i+1)^2-1)(2(m+j)+3)}.
$$

At the last index, compare the two end contributions before estimating the discarded part. Since $(1-d)/(1-dM)\le(1-c)/(1-cM)$,

$$
w_m=\frac{cdM}{(1-c)(1-dM)}\le \frac{cdM}{(1-d)(1-cM)}
=w_0+\frac{cdT_{n-2}(c)}{1-d}
\le w_0+\frac{C_{n-2}}{(M-1)(4m+1)}<w_0+\frac1{4m}.
$$

In the last step we used $C_{n-2}=m(2m-1)$ and $M-C_{n-2}=4m+1$. For $m=1$ the last strict inequality follows directly and $w_0>3/8$ suffices. Suppose $m\ge2$. Then $w_1\le A_{m-1,1}<1/m$. We give the remaining estimate separately.

**Lemma 3.** For every integer $m\ge2$,

$$
\sum_{i=1}^{m-1} A_{i,m-i}<\frac{20m-11}{28m}.
$$

**Proof.** We seek a telescoping upper bound. Start from the straight line between zero and one and correct the increments by a rational term which vanishes at both ends. For $a+b=m-1$ define

$$
\begin{aligned}
S(a,b)&=-3542-1290b+6402a+2295b^2-4486ab-345a^2\\
&\qquad+120b^3+2124ab^2+579a^2b-50a^3,\\
H(a,b)&=\frac{a}{m-1}+\frac{ab S(a,b)}{4096(m-1)^3(a+1)(b+1)}.
\end{aligned}
$$

We chose the coefficients to make the numerator of the following difference positive coefficientwise after the substitutions $i=1+a$, $j=1+b$, $m=i+j$,

$$
H(i,j-1)-H(i-1,j)-\frac{28m}{20m-11}A_{ij}.
$$

Write $Q=(20m-11)ij(4(m+i+1)^2-1)(2(m+j)+3)$. Multiply the difference by the positive factor

$$
4096(m-1)^3Q\thinspace i(j+1)(i+1)j .
$$

The exact expansion has 83 nonzero coefficients, all positive, including its constant. Sum over $i$ to obtain the result.

**Conclusion of Theorem 1.** The correction $11/(28m)$ was chosen to absorb the last index and the weaker kernel bound for $j=1$. Indeed

$$
1-2w_0+w_1/7<\frac{20m-11}{28m}+\frac{1}{4m}+\frac{1}{7m}=\frac57.
$$

Therefore $q(1,y)\ge w_0-(1-w_0)/6-w_1/12>0$. This proves the even case. Parity in $x$ gives the other side.

## 4. Verification

Run [the fixed rational checks](side_check.py) and [the odd comparison](wall_uniform.py) in this directory with Python 3 and SymPy, with assertions enabled.

~~~sh
python3 -B side_check.py
python3 -B wall_uniform.py
~~~

The first program gives seven coefficient counts, in order 36, 5, 6, 4, 5, 6 and 83. The fifth compares the numerator and denominator of $mA_{m-1,1}$, the sixth checks the end correction and the seventh checks Lemma 3. The second gives 97 positive coefficients. Each test uses polynomials of fixed degree regardless of $n$. The derivative and telescoping arguments explain why these finite checks suffice. The estimate alone gives neither the bound on the horizontal sides nor the nonzero-weight condition.
