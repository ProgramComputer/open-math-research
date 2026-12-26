# Independent review of the continuous parameter argument

26 December 2026. Agent-assisted mathematical and code review. I reviewed the [argument](continuous.md), checked its definitions against the primary source, and ran the [checker](check_continuous.py). I also implemented a [second calculation of the residuals](review_check.py). This was an independent review of a partial theorem. There is no Lean or Rocq verification.

**Verdict.** The argument establishes the ratio equality, a minimizing square and a positive rule on $n(n+1)$ distinct interior points for total degrees $8\le k\le33$, $n=\lfloor k/2\rfloor$, and $0<|\theta|<1$. I found no mathematical gap in this range. For $10\le k\le33$ the ratio equality and existence of a minimizing square extend to every $\theta\in[-1,1]$ by the argument below. I make no claim about the number of distinct nodes at equal weights. This review leaves the reported external proof for degrees eight and nine at equal weights outside its scope.

## Comparison with the question

Cui, Ding and Wu use the mean of each opposite pair of face averages in [equation (3.20), p. 12](https://arxiv.org/pdf/2212.05045v1#page=12). On the reference square these are $E\otimes I$ and $I\otimes E$. The ratio agrees with [Lemma 3.20, p. 16](https://arxiv.org/pdf/2212.05045v1#page=16), including the value $+\infty$ for zero denominator. Omitting the zero polynomial has no effect. [Equation (3.47), p. 17](https://arxiv.org/pdf/2212.05045v1#page=17) requires a nonzero minimizer. Theorem 1 provides one of the square form required by [Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20). The original quantifiers include all positive degrees and both polynomial spaces. This result concerns a finite range in ordinary total degree.

## Mathematical checks

* The kernel increments telescope against each monomial of the specified parity. Evaluation at the corner gives equation (1), and subtracting the corner functional gives the annihilation in Lemma 2. For odd $n$ the second kernel uses the other parity. I checked the change of summation order by expanding both kernels into products of increments. For even $n$ the two terms of $B$ have opposite corner contributions. The multipliers after squaring the coordinates have the degrees permitted by the two lemmas.
* The initial Gauss and Lobatto rules have the required degree, and the total Lobatto endpoint mass is $1/M$. The initial squared nodes are simple even on the fixed side. At a simple odd zero on an axis the extra coordinate gives a simple zero in the squared coordinate. At the start the quotient has dimension $rs$ because $f,g$ are coprime and $r+s=n+1$. The divided differences interpolate the nodes and give $H=wJ$. Independence of the multiples is needed only near the start. The resulting moment identities extend analytically.
* At a possible first failure, compactness gives limits for all labels along one subsequence. The identity $H=wJ$ and the exclusion of common zeros imply positive limiting weights and simple roots. Local uniqueness prevents a collision. The fixed factor prevents a change in axis membership, and the other three sides are excluded. Thus lifting preserves the initial number of points. Sign averaging covers odd as well as even total degrees. Positivity of the residual gives the lower bound on every nonnegative polynomial. The equality $q(1,1)=1$ guarantees a positive boundary average of $q^2$, so $L(q^2)=0$ attains that bound. Positivity also forces $q$ to vanish at every lifted point.
* At odd $n$ the exceptional edge requires a sign check. Expanding the numerator of the difference of the two summands gives the factor $a-b$ and the bracket in Section 3. Cancelling the $i=0$ denominators removes the apparent pole at $t=0$. For $0<t<1$ all factors removed in the sign comparison are positive.

## Equal weights and the endpoints

For $5\le n\le16$, normalize the square candidates by $C(q^2)=1$. This is a compact sphere since $C(q^2)$ is positive definite in the finite-dimensional space. Put

$$
Z(t)=\max_{C(q^2)=1}\bigl(X(q^2)+tY(q^2)\bigr).
$$

This maximum is continuous. Indeed its variation between two parameters is at most their distance times the maximum of $Y(q^2)$ on the same sphere. It is at least $1+t$ by the constant test. For $0<t<1$, Theorem 1 gives $Z(t)=z$ and hence $Z(t)C(p)\ge X(p)+tY(p)$ for each nonnegative $p$. Passing to $t=1$ and using a maximizer there proves the equality of the two ratios and attainment at a nonzero square. This passage does not require distinct limiting nodes or a simple leading eigenvalue. [Theorems 5.1 and 5.2, pp. 23–24](https://arxiv.org/pdf/2212.05045v1#page=23) supply $\theta=-1,1$ in the same normalization.

## Interval checks and reproduction

I checked the truncation and rounding allowances, the lower bound used for division, and the residual estimate for the inverse. The root enclosure uses the monotonicity of $\Phi$ only between the proposed value and the true root. The code checks positivity of the denominators at the proposed value. At the true root, equation (1) gives $1-T>0$. Monotonicity of the tail and positivity of its linear denominators keep that whole segment in the required domain. I also checked the Legendre conversion, coordinate factors, integrated divided differences, edge restrictions and signs of the two terms of the determinant.

The second calculation uses the same input enclosures and proposed multipliers. It replaces the final convolution and error accumulation. It evaluates each integer polynomial in the parameter at a radix greater than twice an upper bound for every absolute residual coefficient. Balanced digits then recover every signed coefficient exactly. The uncertainty is summed separately as the product of the total input radii and the total multiplier norm for each polynomial, with the same factor of four as the residual. Both calculations keep repeated cosine frequencies. This cross-check shares the construction of the input models.

Use Python 3.10 or newer with NumPy. I ran Python 3.13.5 and NumPy 2.5.5. In this directory run the following commands.

~~~sh
python3 -B check_continuous.py
python3 -B review_check.py
~~~

The first run passed all 101 intervals for $4\le n\le16$. The second checked 363 identities, with maximum certified error bound approximately $0.9118581$, below $19/20$. Different floating-point proposals may change the final fraction. The endpoints meet exactly, and each partition has total width one. In addition to the identities, the 41 odd-half-degree intervals use the separate sign test.

**Exposition.** The strategy and the distinction between numerical proposals and exact acceptance make the proof readable. The fixed-side discussion explains why a node on a coordinate axis is permitted. For the limiting argument, the normalized sphere above makes explicit why a maximizing square exists even if an eigenvalue becomes multiple.
