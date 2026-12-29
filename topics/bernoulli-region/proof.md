# Why the two-parameter region is convex

The [paper](paper.pdf) gives the complete proof. [Schlemm’s Problem 1](https://arxiv.org/pdf/1405.4496v1#page=3) asks whether the parameter set in Theorem 1.2 is convex. Use the symmetry on p. 11 and the antidiagonal convention in Lemma 3.1.

## Choosing the test

Use the sum and difference coordinates $m=1-p-q$ and $d=p-q$. For $0<m<1$, the test is positivity of the derivative of

$$
g(t)=\frac{\log((1-p+pe^t)(1-q+qe^t))-(p+q)t}{t^2}
$$

between zero and the mode $\log((1-p)(1-q)/(pq))$. Put $X(u)=u\coth u$, $J(u)=X(u)-u$ and $Q(u)=X(u)^2-u^2$ for $u>0$, extending all three by 1 at zero. For each $0<a<s$ with $m=(X(s)-J(a))/s$ impose

$$
|d|<\frac{J(a)}{s}\sqrt{1-Q(s)/Q(a)} .
$$

Lemma 3 proves the equivalence. A sign issue matters here. If $X(s)-ms\ge1$ strictly before the mode, the derivative is negative there. The intermediate value argument in [Sign.lean](lean/Sign.lean) shows that an earlier positive-parameter test would already have failed.

## A line for every test

Keep $r=Q(s)/Q(a)$ fixed as $a$ varies. The right side traces a curve with increasing abscissa and decreasing slope. The key comparison in Lemma 2 is that $(1-Q(u))/(X(u)-1)$ decreases. This forces $X(s)-X(a)$ to decrease along the curve, and the slope formula in Lemma 5 gives strict concavity.

The curve begins at a positive abscissa. Lemma 4 extends the bound to zero by a line with the same slope. Reflection gives a concave bound on the entire interval $[-1,1]$. At the chosen test, its tangent bounds all admissible points. An average of two admissible points satisfies the chosen test too. Every positive-parameter test arises this way.

[Support.lean](lean/Support.lean) implements this argument by maximizing a linear functional on the parameterized curve. [Endpoints.lean](lean/Endpoints.lean) handles the remaining cases, including the strict bound $3d^2<1$ on every nonconstant open chord. See [verification](verification.md) for the scope and checks.

Section 6 of the paper also proves strict convexity of the closure by extending the family of upper bounds continuously to $r=0$ and $r=1$. The two limiting bounds are the sides of the parameter square and the ellipse $m^2+3d^2=1$.
