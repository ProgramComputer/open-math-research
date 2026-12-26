# Independent review of the even cutoff at 9460

Agent-assisted mathematical and implementation review, 26 December 2026, [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726).

**Verdict.** The corrected comparison passes. For even $n=2m$ and odd $N=n+1$ with $9460\le N\le 2^{20}$, both sorted orders satisfy

$$
\left|\frac{Y_N-1-\rho}{\delta}-I\right|<.145
$$

for $1\le b\le a\le513$, $0<t\le1$ and $0<\delta\le6$. At the secular root this implies $tY_N/\delta>.0115$ under the [arithmetic assumptions of the earlier radial certificate](https://github.com/ProgramComputer/open-math-research/blob/50a841166993ab6f8bdfc9438da9279bfe304f31/topics/cell-average/central/explicit/integral/accuracy.md#3-propagation-through-the-sampled-formula). I used its reviewed bound $tI>-.20$ as an input. I did not regenerate the integral samples.

The first admissible $N$ is 9461. The previous tail starts at $N\ge2^{20}$, so there is no gap between the two ranges of odd $N$. Together with the [existing continuation and axis arguments](https://github.com/ProgramComputer/open-math-research/blob/50a841166993ab6f8bdfc9438da9279bfe304f31/topics/cell-average/central/explicit/integral/README.md#how-the-proof-fits-together), this gives the square optimum for every even $n\ge9460$, both $k=2n,2n+1$ and all directional weights. The product rule handles $t=0$. This is a partial result on [Cui, Ding and Wu's Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20). It supplies no new conclusion for odd or smaller half-degrees. There is no Lean or Rocq verification.

## Mathematical checks

I compared the corrected argument with the [projection, transfer and radial formulas at 50a8411](https://github.com/ProgramComputer/open-math-research/tree/50a841166993ab6f8bdfc9438da9279bfe304f31/topics/cell-average/central/explicit). I checked the following points independently.

1. **Normalization.** In the two end terms of the secular equation, the factors after $t/\delta$ and $t\rho/\delta$ are at most one. For the first, the needed inequality is $t(2N-1)\le\delta(z-t)$, which follows from $\delta\ge t$ and $z-t\ge M\ge2N-1$. The interior majorant uses only $M<z\le M+6$ and $t\le1$. Its remainder decreases for $m\ge4096$. This gives $t(1+\rho)/\delta>.3565$, with the factor $t$ needed for small weights. The new error after multiplying by $t$ is at most $.145$. The prior localization puts a possible interior triple in this angular domain since $N\sin(513/N)>512$.

2. **Transfer.** The transfer estimate from $k$ to $j$ follows by contraction below $\lceil 1/w\rceil$ and the preserved quadratic form above it. The second-component estimate also works for $W=Nw$ just below one. The smaller eigenvalue at $N+1$ is positive since $2W+w>1$. Thus the norm estimate from arbitrarily large odd initial degrees still applies. The two-solution argument bounds the even degree $k-1$ used in the rotated column. In passing from $W$ to $c$, the inequalities $2W-1\ge .999(2c-1)$ and $2W+1\le 2c+1$ justify the loss in $\tau^2$.

3. **Regular vector.** The quadratic coefficient in each diagonal of the symmetric step has magnitude $(1+r_j)/4$, the midpoint of the allowable interval for the exact coefficient. The higher terms cost at most $\theta^3/(6j(1-\theta/4))$. At $j=1$ only the top row enters, and the linear term there agrees exactly. In the product from $k$ to zero the discrete factors above $j$ supply the weighted bound $\sqrt{j\theta+3.36}$. The exact first row below $j$ supplies the second factor in the quadratic error. This yields the stated $.37$ and $2.8$ bounds. The harmonic sum is multiplied by $\epsilon$ before replacing it by $10.2/9460$.

4. **Terminal vectors and leading terms.** I checked both continuations away from a node, including the use of $g(r)/r$ in first order. In second order the bend contains $v^2$ in $1-\lambda$, so the bound on $X-1$ must use the larger angle $a$. The corrected code does so. The common leading error keeps $d$ in the denominator until the factors $1-t$ and $\delta$ have been canceled or bounded. The degree-one recurrence gives $sp-H(1)=-u^2H(1)-suQ_1$ and $J(1)-\beta=vQ_1/r$ for the respective states. These give the required two small errors without a lower bound on $t$.

5. **Mixed products.** I expanded the finite coefficient and both products before bounding them. Charging the coefficient discrepancy against $A^N Y+D Z_C$ retains the row height at $h+\epsilon$. The ratios involving $P_i,P_j,P_{j-1}$ use $h\ge2\epsilon$, $l\ge3\epsilon$, including the two extreme indices. In the alternate column sum the cells run from $l$ to 1. Its common measure has mass at most $h/l$. The transfer defect decreases along these cells, but $T(b,x_k)$ can increase to one. Dividing the whole error by $T(b,l)$ suffices. I checked both endpoint formulas using the scalar bounds in this range.

6. **Shift and quadrature.** The first row of the inverse half rotation has a positive sine entry. Consequently the approximation is $F(h+\epsilon)+\epsilon F'(h+\epsilon)/2$, and the telescoping correction has the positive sign shown in the proof. The Taylor errors have total coefficient $1+1/6+3/4<2.1$. Freezing $g$ costs $1+1.5$ times the derivative integral scaled by $\epsilon A T(a,h+\epsilon)$. The implementation adds the two outer boundary costs before minimizing over the two whole sums. The omitted right tail bounds $\epsilon\log(1/(2\epsilon))$, which stays bounded as $N$ increases.

## Arithmetic and coverage

I checked the interval operations, including the integer square root, upward division and the geometric remainder in the logarithm. The logarithm majorant enters only increasing expressions. The dyadic panels cover $[2^{-20},1-2^{-19}]$, which contains the actual centered cells. The midpoint and complement intervals enclose the true pair even at the first and last cells. All terms added outside the cells are nonnegative. Angular splitting preserves the diagonal, including equality. A box can be omitted only if its least column angle exceeds its greatest row angle.

With Python 3.13.5 and Apple Clang 21.0.0 on arm64, assertions enabled, I ran the following commands in a directory containing the two checker sources.

~~~sh
python3 -B constants.py
clang++ -O3 -Wall -Wextra -Wconversion -std=c++20 -fsanitize=undefined,unsigned-integer-overflow -fno-sanitize-recover=all fixed.cpp -o fixed
./fixed
~~~

The scalar check passed. The sanitizer run gave the following exact upper bounds.

| Order | Calls | Accepted boxes | Largest upper endpoint |
| --- | ---: | ---: | ---: |
| First | 236 | 97 | $318684518358/2^{41}$ |
| Second | 297 | 119 | $318112326336/2^{41}$ |

I also varied the arithmetic and subdivision in a separate run of the same cost formulas. I used scale $2^{42}$, 16 subintervals per panel, and split the longer angular side, choosing the row on ties. After doubling the lower endpoint $k$ times to obtain $z\in[1/2,1]$, I used $d=(1-z)/(1+z)$ and the upper bound

$$
k\cdot .693148+2d\left(\sum_{j=0}^{7}\frac{d^{2j}}{2j+1}
+\frac{9d^{16}}{8\cdot17}\right).
$$

The tail follows from $d^2\le1/9$. This run accepted 1131 and 1763 boxes respectively. The largest endpoints were $636901608888/2^{42}$ and $637678389685/2^{42}$, again both below $.145$. This is a consistency check of the implementation. The proof uses the supplied checker.

The reviewed SHA-256 digests are

~~~text
55bb525715713ac9c79f9e22d051c2dbcccb5480615e4e35e80ffeb92cac44f9  fixed.cpp
5fb4aaafc11a20e8f09f4fb6454b70bbfcc181ef28e2ab37736e697758a1dfe4  constants.py
~~~
