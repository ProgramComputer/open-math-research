# Independent review of the odd angular estimates

Agent-assisted mathematical review, 26 December 2026. I checked `uniform.md`, `uniform_checks.py`, `obstruction.md` and `obstruction.py` against the odd continuation in `path.md`, the existing exchange proof and the cited estimates. I did not contribute to the argument.

**Verdict.** The angular exclusion passes for interior triples of that continuation with $0<t<1$ and $n=2m-1$. The obstruction passes for the original extension (10) at the stated point. Neither result decides the full square conjecture. A triple would be necessary for failure in the continuation argument, and the obstruction point is not even a common zero. No Lean or Rocq coverage was checked or claimed.

## Details to spell out in the proof

I found three short steps that need more explanation. The following computations supply them without changing a numerical bound.

1. **Scalar bound in Lemmas 2 and 6.** The terms in the cited criterion and those in exchange (12) use opposite orders of summation. At $z=M$ and $t=1$, put $f_i=C_i/(M-C_i)$ for $i<m$ and $g_j=B_j/(M-B_j)$ for $j<m$. For $j=m-i$ the criterion uses $(f_i-f_{i-1})g_j$ and the exchange equation uses $f_i(g_j-g_{j-1})$. The first sum over $1\le i<m$ exceeds the second by $f_{m-1}g_0$ by telescoping. This proves the required comparison. The estimate on $S/(th)$ uses the second sum with the indices exchanged. The criterion bounds at $4096$ and $512$ are below $0.653$ and $0.665$, respectively.
2. **Transfer norm in Lemma 3.** To get the factor $1/(2ju)$ on the second line of the square-root estimate, the preceding line needs $2i/g_i\le 1/(2j)$. The cited $g_i\ge2mj$ alone is insufficient for $i>m/2$. The exact formula $g_i=D+(2j+1)(m+i)\ge4ij$ gives the asserted factor for all $i$.
3. **The term with $d E_m$ in Lemma 5.** The estimate uses $V_j\mathcal N/A_\ast\le 3.01\omega_j/j$ in addition to $dE_m/H\le1$. This follows from $V_j\le1.001th\omega_j/j$, $th\mathcal N^2/A_\ast\le3.002$ in the proof of Lemma 2, and $\mathcal N\ge1$. This direct argument avoids any assumption on the size of $H$ in the original order.

## Transfer, summation and normalization

The original top coefficient satisfies $V_m\ge0.347th$ for $m\ge4096$. On reversal, $t(2m+D)\ge2m$ absorbs the term subtracted in $A_\ast/\mathcal N^2$. In the original order $A_\ast/\mathcal N^2=2m/(2m+th)$. Both inequalities remain useful for arbitrarily small positive $t$. In the bound on $R_i$ one may take the larger of the two positive pairs in parentheses. Each pair is bounded by $1/(8i)+0.251/j$ or its transpose. With one index at least $2048$, the products of the linear ratios are below $6.01$ if the smaller index is at least two and below $10.01$ otherwise. These estimates give $8/\min(i,j)$ with the displayed normalization.

I verified the one-step state recursion, the determinant $2i(1+D\tau_x)$ of the two rows, and the corrected recurrence. The action on the top state is evaluated at one fixed point, so no derivative of $\tau_x$ enters. The backward matrices have determinant one and preserve the indicated $Q_k$. The smaller normalized eigenvalue is increasing in $k$ and the eigendirections are fixed. In the backward product the exit index is $2i+1$. Rescaling the inverse gives the factor $\sqrt{i/m}$ in the forward estimate. At $iu\ge1$ and $iu\ge8$ the respective losses are bounded by $\sqrt{5/3}$ and $\sqrt{33/31}$. The first Legendre solution has the stated energy bound. The imaginary product for $J_i$ costs at most $\sqrt{1+1.5^2}/(2x)<1.25$ after removing $u/\sqrt{mi}$. For $r<1$, iteration of the recurrence from $m$ down to $i\ge1$ gives the harmonic sum in the text.

I checked the short intervals, variation of $V_j/H$, partial sums of $\Theta_j^y$ and the integral bounds in Lemma 4. In the partial sums the inverse of identity minus the two-step rotation has norm $1/(2v)$, also at $y=0$. Bounding the sum of perturbations uses $\sum_{k\le j}k^{-1/2}\le2\sqrt j$. The endpoint and variation bounds give the two alternatives $138$ and $17.6r$ before multiplication by $\eta$, with remaining terms $1.2r+3.41\sqrt r$. The two cases above $r=1$ and the smaller interval all give the claimed constant $43$.

In exchange (8), the terms with $l=0$ give the endpoint correction, the term with $dE_m$ and $\mathcal A H$ at a triple. For $i=m$ and $l>0$ one has $\Xi_{ml}=D_m W_l'$. All the inner $\Xi_{il}$ are unchanged by the same replacement. These facts give (6) directly. In (7), bounding $yE_j$ avoids division by a coordinate that could be zero. I checked the two ranges of the table against (1), (3) and (7). For the first inner sum use $\sum b_k/k\le3.25(1+\log r)$ when $r>3$. For the second part use $\sum_{l>i}\sqrt{m/(lk)}\le4.45\sqrt j$ by splitting at $j=m/2$. In bounding terms containing $1/v$ use $1/(mv)\le1/4096$ before maximizing in $m$. The four scaled bounds are $8.37,1.1,1.3,2.6$. Their sum is below $14$. The combined bound in (6) is below $64$.

## Transfer of the equal-weight estimates

I checked the passage to unequal weights in the two shifted divided differences. The original odd row is $\gamma q$. Only the modified row needs division by its coordinate, which is nonzero at a triple. For the modified derivative term the extra integral vanishes by oddness. For the added Legendre value, orthogonality kills the integral against the divided difference of the column, leaving its shifted value and the endpoint term. The top row adds a real multiple of the value to the derivative, so the imaginary part in the Wronskian and its lower amplitude bound are unchanged. Swapping the rows and coordinate order preserves the full residual test by annihilation of the mixed divided differences. At a corner averaging over the modified variable cancels its division. The other factor has mean absolute value one. The endpoint cost is bounded by $2ab\gamma^2/(A_mV_m)\le6/0.335<18$.

The amplitude and derivative estimates for ordinary entries use the Legendre equation and endpoint energy. The small-argument bound for the shifted derivative uses $aC_i\le C_i/M$ or $bC_i\le C_i/M$. Both column denominators are at least $M-B_{j-1}$. Thus the bounds on the ordinary entries and the imaginary-product determinant hold in either order. I checked the integral comparison in the one-dimensional majorant of `tail.md`. At $512$ its constant part is below $13.089$, the weighted sum in (7) there is below $0.38036$, and the minimum term in the reverse estimate costs less than $2.529$ in the numerator. In (9) the extra value term costs at most $D$, absorbed by the denominator $D+G_j$. This gives the lower bounds $0.64$ and $0.58$ for the two normalized factors. For $k=m$ the sum $\sum_{i<m}a_i U_{m-i}(1)$ is less than $13m$ using $\omega_i\le2.5$. Applying $\log(2m/r)\le m/512$ gives a scaled last-row error below $0.016$. The three errors in the draft total less than $0.64\cdot0.58$.

## Obstruction and reproduction

I audited the integer interval operations, including division of signed numerators. The Legendre error state contracts under a diagonal contraction followed by a rotation. A local error in the value perturbs that state by precisely its magnitude. The bounds $1/u<41$ and $1/x<2$ cover the stored even and odd entries. Each pair of projection roundings costs at most $\sqrt{1+(x/u)^2}/L<42/L$ in the row norm. The four prefix sums have the correct signs for exchange (10).

I also reconstructed the example using [a separate check](independent.py). It brackets the spectral root with the first-variable kernel increments. It advances the column $(P_k,xP_k')/x^{k\bmod 2}$ one degree at a time using exact integer numerators and a common denominator. The two projections run backwards with the transposed matrices. It recovers the modified top coefficients from the corner value and the top coefficient identity. Finally it evaluates the full determinant (8) by suffix sums and uses (11) to recover both extensions. This avoids relying on the recurrence rounding allowances or the prefix-sum implementation of (10).

I ran the following commands with assertions enabled, Python 3.13.5, SymPy 1.14.0 and mpmath 1.3.0. Run the first two in the directory holding the draft scripts and the last in this review directory.

~~~sh
python3 -B uniform_checks.py
python3 -B obstruction.py
python3 -B independent.py
~~~

All passed. The independent enclosures give $-0.086883<F<-0.086882$, $-393317.445<P-G<-393317.444$ and $1.39033<F_\ast<1.39034$. The original integer certificate establishes the claimed strict comparisons. The additional interval computation is a cross-check.

The SHA-256 prefixes of the reviewed files are `07e27b7c2c4f` for `uniform.md`, `2d4379833cb4` for `uniform_checks.py`, `aa59cdfc72ee` for `obstruction.md` and `cda8becf2e2a` for `obstruction.py`.

The proof now includes all three clarifications above. The hashes refer to the drafts before clarification and Markdown formatting.
