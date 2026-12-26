# Review of the horizontal exclusion

**Pass after correction**, 26 December 2026. Independent agent-assisted mathematical and readability review. No Lean or Rocq verification.

I checked the [proposition and estimates](../horizontal.md), [degree checker](../checks.cpp) and [scalar checker](../scalar.py). For even $n=2m\ge256$, $0<t\le1$ and the [effective bend](../../../effective-even/horizontal.md), they exclude $Q=G=W_e=0$ throughout $0<s<1$, $0<r\le1/2$. The new degree loop covers all 4,602 even $n$ from 256 to 9458. For $n\ge9460$ we have $(n+1)\sqrt3/2>8192$, so the [earlier exclusion](../../sharpen/README.md) and [small-weight extension](../../sharpen/small.md) apply.

I compared the aim with [Cui, Ding and Wu, arXiv:2212.05045v1, §3.7, Conjecture 3.2, p. 20](https://arxiv.org/pdf/2212.05045v1#page=20). The authors ask for a square attaining the optimum for all degrees and weights. In the total-degree problem, the [continuation](../../../path.md) uses $n=\lfloor k/2\rfloor$ and $t=(1-|\theta|)/(1+|\theta|)$ after exchanging axes. The [modified rule](../../../bend/bend.md) leads to the [scaled polynomials](../../../even-axis/matrix.md#1-notation). Removing the horizontal band leaves other possible obstructions, in particular $r>1/2$ at intermediate even half-degrees. This supporting result alone gives no new all-weight degree cutoff for the conjecture.

## Correction found in review

The initial bound on $Y_j$ missed the step taking $Y_m$ to $Y_{m-1}$. The terminal estimate bounds $|Y_m|$ by $1.14 S/N$. Each backward step can add $S(1/(2j)+1/(2j-1))$ at the current $j$. Thus for $i=m-j$ the required coefficient is

$$
L_i=\frac{1.14}{N}+\sum_{l=j+1}^m
\left(\frac{1}{2l}+\frac{1}{2l-1}\right).
$$

The original loop initialized $L_1$ at $1.14/N$. Its bound $.660$ for the first sum of (7) did not follow. I tested the repaired initialization on a separate copy. The author then updated the proof and both programs. With the first step included, the checked maximum is $.689884878$ at $n=256$. The new bound $.690$ entails raising $b_1$ below $u=.15$ to $1.030$. I reran the corrected programs. All five final margins still pass.

## Mathematical checks

1. I used the reviewed [projection algebra](../../projection.md) at a triple and the [transfer estimates](../../transfer.md) as inputs. In the second order the denominators are positive for $0<t\le1$. The projection identity requires no lower bound $t\ge1/4$. I used the terminal formulas and the endpoint identity from projection Lemma 3, with fresh estimates in this range of $N$. Its large-radius numerical bounds are unnecessary here.
2. The [secular sum](../../../even-axis/horizontal.md#1-the-two-competing-oscillations) decreases with $z$ term by term. At an interior index none of its denominators vanish at $t=1,z=M$. The endpoint bounds use $d\ge1$ and $\delta\ge t$. Hence $1-.6515<(1+\rho)/\delta$. I checked the sign of $1-hv^2$, the bounds on $X,M_f$, the shift in the real second solution, and the factor $2/\pi$ when the leading bracket is normalized. For $r\ge.1$, the constant in (2) must retain its dependence on $\sigma$ before division. The estimate $1-.003\sigma$ follows from $\rho\le\delta\ell$, giving $B_0/\sigma>1.46$.
3. For the mixed sums the column terminal vector in (6) is the sum of the two vectors before applying the same linear functional. Taking its norm preserves the required bound. In (7) the coefficient on the interior row value is $c_{i+1}Y_{j-1}-c_iY_j$. Substituting the column recurrence gives exactly the two losses in (7), with the [coefficient ratio](../../sharpen/mixed.md#3-exact-row-difference-and-summation) valid through $j=2$. The final $j=1$ has only the terminal term. For $S\ge2$ the two envelopes for $|Y_j|/\sqrt S$ cross where $L_i S^2=Z_i' S+N^2/T_j$. This yields the square root in the first sum bound. The second sum uses tangents of concave square roots with positive slopes.
4. In $S_2$ the derivative difference in $(4j+1)P_{2j}$ produces a minus sign on the second diagonal. The sign of $\xi_i\xi_j/\xi_m$ cancels it. I checked the terminal $j=0$ there by $\mathcal H(1)=sP_N(s)-u^2 Z_N(s)$ for the shifted solution. The extra $i=0$ on this diagonal restores symmetry for the moment bounds and is excluded from the cosine sums. Only the exact comparison coefficients need to be symmetric. The [wave estimates](../../../effective-even/horizontal.md#2-the-complex-equation) give (8) after both shifts and the product identity. The determinant of the two free waves has the positive cosine sign.
5. In Section 4 the derivative comparison at $s$ requires $u\ge.85$ and the energy estimate **before** rounding $\sqrt{2/\pi}$ to $.8$. Direct use of the rounded estimate in (5) would lose the factor $1.001$. I made this step explicit in the proof. The unrounded bound gives a factor below $1.0002$. For $r$ the assumed small phase gives $(N+.5)r<2.223$. The derivative and its average each have error below $.0002$, costing less than $.004$ after multiplication by $t$ and $d$ and addition. This contradicts $F=g(r)/r$.
6. Equation (9) follows from Cauchy–Schwarz in the two normalized Legendre coordinates. On each interval with fixed upper bounds on the losses it is bounded below by an affine function minus the norm of an affine vector in $\rho$. The restriction from Section 4 uses the upper endpoint of the interval in $h_\ast$, retaining every admissible $\rho$. Testing both endpoints follows by concavity.

I also clarified the distinction between the scalar $H$ and column operation $\mathcal H$, the role of the first recurrence step and the dependence on $\sigma$ in the first exclusion.

## Arithmetic and reproduction

I used Apple Clang 21.0.0 with signed 128-bit integers and Python 3.13.5 with the standard library. Use Python 3.8 or newer with assertions enabled. From this review directory run

~~~sh
clang++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all ../checks.cpp -o /tmp/horizontal-phase-audit
/tmp/horizontal-phase-audit
python3 -B ../scalar.py
python3 -B constants.py
python3 -B first_degree.py
python3 -B boxes.py
~~~

The full C++ run passed its 19 bounds without a sanitizer diagnostic. The variation maximum was $11.230164376$ at $n=9458$ and the cosine loss was at most $.098232116$, largest at $n=256$. I checked that divisors in the upper-bound arithmetic are exact or rounded down, including $.866^2$ and the radicands for the tangent denominators. The integer corrections after floating square-root initialization certify the endpoints. The cosine grid uses rational half-angle coordinates. Truncation toward zero bounds the multiplier norm by one. The accumulated error in the grid sum is below the reserved $.0001$, and the interpolation allowance uses the second derivative. Integer products and signed sums fit the declared types. The original scalar run passed, with its smallest margin above $.00811984$.

The three independent scripts have different scopes.

* [constants.py](constants.py) checks scalar constants, phase estimates, rounding allowances and case limits by rational inequalities. It encloses $\pi$ using Machin's formula and obtains lower trigonometric bounds from alternating series. Expect a single pass line.
* [first_degree.py](first_degree.py) recomputes all 19 estimates at $n=256$ only. It uses binary square-root enclosures, sums the corrected recurrence from the terminal degree for each column, and takes the square root of the exact $W_{ij}^2$. The first sum of (7) is below $.689884596$. For the cosine bound it uses a grid with $P=10$ and a real Chebyshev recurrence. A local error of at most $2^{-42}$ contributes at most $(j+1)2^{-42}$ after another $j$ steps by $|\sin((j+1)\theta)|\le(j+1)|\sin\theta|$ and continuity. The script allows $2\cdot10^{-9}$ per coefficient for comparison with the original rounded weights. Its cosine loss is below $.095530191$.
* [boxes.py](boxes.py) checks the mixed estimates and all five final margins on separate partitions. It tests positivity before squaring the available budget and comparing with the squared loss. In table order it checked 1,024, 512, 81,920, 77,632 and 64,768 nonempty boxes. The lower bounds are respectively $.055$, $.086$, $.103$, $.122$ and $.008$.
