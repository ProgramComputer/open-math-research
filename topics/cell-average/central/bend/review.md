# Independent review of the changed auxiliary polynomial

**Pass for the stated partial theorem.** Agent-assisted review, 26 December 2026 UTC. I checked [the proof](bend.md) and independently reproduced the positive rule for total degrees 148 and 149 at $|\theta|=63/1999999937$. This repairs the [earlier support obstruction](../axis-even/axis.md) at its right endpoint. The general conjecture remains open. There is no Lean or Rocq verification.

## Original claim and reduction

I compared [Lemma 3.20, p. 16](https://arxiv.org/pdf/2212.05045v1#page=16) and [Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20) of Cui, Ding and Wu with the [normalization used here](../path.md). After exchanging coordinates if necessary, the denominator is $(1+|\theta|)(X+tY)$. Positivity of $L$ on the nonnegative cone gives the lower bound $1/((1+|\theta|)z)$ for the ratio, including the paper's convention of infinite ratio at zero denominator. The square attains equality. Its area integral is positive since $q(1,1)=1$, and the identity $L(q^2)=0$ then makes its denominator positive. This gives both equality of the two infima and attainment in the stated cases of the total-degree space.

The three terms of $B_e$ have pairs of degrees $(0,n+1),(n,1),(n-2,3)$. In each pair at least one index exceeds the corresponding degree of any test monomial through degree $n-1$. Orthogonality removes the product integral and the corner values cancel. The vertical sides are excluded by the [angular result](../angular.md). The strictly positive coefficient $1-e$ preserves the strict inequality on the horizontal sides. On the axis, dividing $q(x,0)$ by $x-s$ produces a leading odd power and then the coefficient $s[x^n]q(x,0)$ at degree $n-2$. This gives the stated linear correction.

## Interpolation and signs

The determinant at a simple zero divided by its Jacobian is a cardinal polynomial of degree at most $2n-1$. At another common zero, the displacement vector is a nonzero null vector by telescoping. Any common factor must be nonzero at each simple intersection. After division by this factor, the evaluations still annihilate the two spaces of multiples. Their sum has the stated codimension by coprimality, including the case in which the product degree is $2n+1$. The independent evaluations force the common factor to have degree zero. The original multiples therefore account for the entire kernel of evaluation through degree $2n$. Uniqueness of the representing weights and reflection symmetry give exactness in degree $2n+1$.

I checked the compressed integral in Lemma 4. The term with $g$ uses orthogonality against the divided difference of $K$. The two lower terms use $q_s(r)=0$. At each corner the numerator reduces to $B_e(s,y)$. The two endpoint averages give $s/(1-s^2)$ and $B_e(s,1)/(1-r^2)$, so the correction has coefficient $-ab$. The separate value for $j=0$ in the second moment of $D_j$ is necessary and is included.

The [submitted checker](verify.py) rounds interval endpoints outwards, tests every divisor for a fixed nonzero sign and uses rational endpoint signs for the scalar root. The matrix enclosure contains the derivative averaged on any segment within the box. Invertibility throughout that enclosure gives uniqueness. The strict inverse step bound gives existence by Brouwer's theorem. Axis roots stay on the axis by uniqueness. The 37 axis boxes and 1,369 open-quadrant boxes give 5,550 distinct interior points after reflection.

## Separate calculation

The [independent checker](independent.py) uses the same [proposed centers](centers.txt) and imports no code from the first calculation. It checks a rational bracket for $z$ with the kernel increments in $y$, expands the Legendre polynomials by Rodrigues' formula and differentiates their monomial coefficients. It recomputes the box, Jacobian and inverse step bounds.

For the sign check it integrates the two determinant products separately under $I\otimes I-aE\otimes I-bI\otimes E$. For polynomials $A,B$ and $M=I$ or $E$, the coefficient of $r^j$ in $M(A\thinspace \Delta_r B)$ is

$$
\sum_{l\ge0} [y^{j+1+l}]B\thinspace M(y^l A).
$$

This follows by dividing each monomial difference and allows the entire calculation without Lemma 4. The checker compares the signs and absolute bounds for $W$ and $J$ directly.

The second calculation uses balls in units of $2^{-448}$. After rounding powers down successively at a box center, the error of power $i$ is at most $i$ units since the coordinate has magnitude at most one. The sum of $i$ times the upper absolute bound for coefficient $i$ controls both this rounding error and the polynomial's derivative on the cell. The latter bound times the box radius encloses the variation away from the center. The product and dot product calculations allow separate rounding errors for the center and the radius.

With Python 3.10 or newer and its standard library, run these commands here.

~~~sh
python3 -B verify.py
python3 -B independent.py
~~~

Both passed on Python 3.13.5. Both certified all 1,406 boxes and a residual weight strictly greater than $10^{-6}$ at every node.
