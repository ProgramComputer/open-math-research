# Independent check of the negative weight

Agent-assisted review, 26 December 2026 UTC. **Pass for the obstruction to this support.** The [axis calculation](axis.md) rules out the specified joint zeros at the right endpoint. It leaves [Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20) open. The conjecture imposes no condition $B=0$ on a residual rule. There is no Lean or Rocq proof.

I checked the telescoping determinant at $r=0$. The two terms removed on changing the order of the coordinates have factors $q,B$ respectively, and each product has degree at most $2n-1$. The remaining factor $H$ vanishes at the corners. Its $F_n$ part integrates to zero by orthogonality in $x$. Testing the odd polynomial $F_{n+1}(b,y)$ against $(G(y)-G(0))/y$ shows that the sign of $\mu_b(G)$ is the sign of $G(0)$. It is negative for $n=74$. Thus positive $T$ indeed gives negative $W$.

In [the first computation](check_axis.py), the scalar equation is strictly decreasing in $z$ and increasing in $t$ on the indicated box. The interval bounds at opposite corners enclose the full branch. In the formula for $Q$, the positive dividing coefficient $d_m$ uses $w_0-w_{-1}$, with the final appended zero serving as $w_{-1}$. Both the recurrence for divided differences and the two endpoint subtraction agree with the integral under $\mu_a$. I reproduced both strict signs of $T$ and the two nonzero derivative bounds.

## Separate computation at the right endpoint

I also reconstructed the negative weight with [a second implementation](independent_axis.py). It obtains $z$ using the scalar equation with the axes exchanged in the even parity block. It sums the increments in $y$ first. It uses bisection on a grid of step $2^{-360}$. To compute $R(x,0)$ it sums the increments in $x$ first, using

$$
\Delta U_i(a,x)=\frac{(4i+1) F_{2i}(a,x)}
{(1-aC_i)(1-aC_{i-1})}.
$$

This follows by subtracting the two Legendre sums. Each positive rational multiplier before the factor $D_{2j}(0)$, $j=m-i$, decreases in $z$ since it is a product of positive constants and factors $z/(z-c)$ for $c\ge0$. The checker uses both endpoints, then multiplies by the signed factor. Rodrigues' formula supplies each monomial coefficient. Dyadic operations round down at the lower end and up at the upper end.

For even $i$ the integral of the divided difference of $x^i$ is

$$
\sum_{0\le j<i,\thinspace j\text{ even}}s^{i-1-j}\left(\frac1{j+1}-a\right).
$$

The checker integrates term by term before evaluating at the interval for $s$. This order matters for the enclosure. An initial attempt to perform interval synthetic division before integration gave too wide a bound to decide the sign. The final calculation requires no approximation to a Legendre function of the second kind.

With Python 3.10 or later and the standard library, run both commands in this directory.

~~~sh
python3 -B check_axis.py
python3 -B independent_axis.py
~~~

Both passed. The second script verifies a sign change of $R(x,0)$ across the right-end root bracket, a negative derivative throughout, $B_y<0$ and a positive divided-difference integral. The factor relating $R(x,0)$ to $Q(x)$ is positive. Consequently $J>0$ and $W<0$ at this joint zero. The interpolation determinant takes value $J$ there and zero at every other permitted node, contradicting any nonnegative weights on that support.
