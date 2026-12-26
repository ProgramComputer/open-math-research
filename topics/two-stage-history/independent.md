# Independent mathematical and specification review

**Agent-assisted review, 25 December 2026.** I find that the argument disproves the square prediction for every $m\ge256$. It proves existence of the least optimal history and the strict bound $24k_0(2,2m-1)>25m^2$. The first failing order and the exact least histories remain undetermined by this argument.

## The question and the Lean statement

David I. Ketcheson defines $k_0$ by a global maximum and proposes the square formula in the paragraph beginning “Furthermore” in [*More absolute monotonicity conjectures*, 19 May 2012](https://mathwiki.kaust.edu.sa/david/More%20absolute%20monotonicity%20conjectures?revision=60b31fb40700086d4f7225810447091afa9e3bb4). The [specification](lean/SQuestion.lean) compares each positive length with **all** positive lengths. Taking the least maximizer permits ties and unused positions. Neither a local plateau nor the number of nonzero coefficients determines this minimum.

I checked [the polynomial definition](../odd-threshold/lean/KPolynomial.lean) against the 2009 dissertation. The $k$ lags are $1,\ldots,k$ with degrees at most two. Rows through $p$ match [equations (2.16)–(2.19), p. 13](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=35), including the constant term of (2.17) as required by (4.9a). All derivative orders including zero use the same interval $(-r,0]$ as in [Definition 3.2.1, p. 23](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=45). Thus the supremum of common positive radii agrees at every positive optimum with [Definition 4.2.1, pp. 40–41](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=62). Adjoining zero cannot create a maximizer once a positive value is realized.

## Why every optimal length qualifies

For $T=I-D/r$, Taylor expansion at $-r$ gives nonnegative weights on powers $(1+z/r)^j$. Testing the order equations on reflected powers $(k-X)^a$, which span degrees through $p$, gives

$$
\sum_{i=1}^k\sum_{j=0}^2 v_{ij}(T^j f)(i)=f(0).
$$

I checked [the Taylor conversion](../odd-threshold/lean/KTransfer.lean) and [the reflection](../odd-threshold/lean/KOrder.lean). The constant test gives mass one. At fixed $k$ the weights lie in a compact simplex, so a sequence approaching a positive supremum gives a feasible limit. Equivalently, [the formal argument](lean/SFixed.lean) excludes infeasibility by continuity of the finitely many strict separator tests.

Set $p=2m-1$, $U=T^{-1}$, $A(f)=(Uf)(0)$ and $M(f)=(U^2f)(0)$. The [sharp grid](../two-stage-threshold/lean/GJump.lean) represents $A$ through degree $2m$ at some $r>0$ by finite nonnegative weights $w_i$ on the nonnegative integers. Since $rA(Xf)=M(f)$, testing $XT^2f$ gives feasible weights $riw_i$ on stage two, with zero mass at lag zero.

The grid admits a nonzero polynomial $XH$ of least degree $2m$ that is nonnegative on the grid and has $A(XH)=0$. This gives $M(H)=0$ and $\deg H=p$. For each $i\ge1$, $H(X+i)$ is nonzero and nonnegative on the nonnegative integers. Minimality gives $(UH)(i)=A(H(X+i))>0$. The [two-draw argument](../two-stage-threshold/lean/GSum.lean) gives $(U^2H)(i)>0$ since at least $m+1$ positive-weight nodes yield at least $2m+1$ distinct sums.

Testing $U^2H$ at $t>r$ gives strictly positive entries by $T_t=(1-r/t)I+(r/t)T$, [excluding every larger radius](../two-stage-threshold/lean/GExplicit.lean). At $r$ the first two entries are strictly positive and the third is $H(i)\ge0$. Thus every feasible tuple there has only stage-two mass. Testing $U^2f$ now gives $M(f)=\sum_i v_{i2}f(i)$ through degree $p$. The Lean lemma proves the needed positivity consequence directly. The [resolution](lean/SResolution.lean) uses a padded witness only for existence, then applies this reasoning to an arbitrary maximizing length. No uniqueness assumption is needed.

## Independent calculation

With $Y=rX$, the finite geometric expansion of $U$ gives $M(Y^a)=(a+1)!$. I used the explicit polynomials

$$
L_i(Y)=\sum_{j=0}^i(-1)^j\binom{i+1}{j+1}\frac{Y^j}{j!}.
$$

Indeed $M(Y^hL_i)$ is $i+1$ times the alternating binomial sum of $(j+2)\cdots(j+h+1)$ over $0\le j\le i$ with weights $(-1)^j\binom{i}{j}$. Finite differences give zero for $h<i$ and $(-1)^i(i+1)!$ for $h=i$. Hence $M(L_i^2)=i+1$. Comparing coefficients gives $YL_i=(i+1)(2L_i-L_{i-1}-L_{i+1})$ with $L_{-1}=0$.

For $q=\sum_{i=0}^{m-1}c_iL_i$ and $c_m=0$, this yields [the two forms](lean/SExpansion.lean)

$$
N=M(q^2)=\sum_{i=0}^{m-1}(i+1)c_i^2,\qquad
E=M(Yq^2)=\sum_{i=0}^{m-1}(i+1)(i+2)(c_i-c_{i+1})^2.
$$

The [endpoint tests](lean/SEndpoints.lean) multiply the square by $Y-r$ and $rk-Y$. Both products have degree at most $p$, so $rN\le E\le rkN$.

[independent.py](independent.py) needs Python 3.8 or later and only the standard library. I used Python 3.13.5. Run the check from this directory.

```sh
python3 independent.py
```

The script checks the following two gaps by Newton interpolation about $m=256$.

- For [the lower trial](lean/SLow.lean), $c_i=(m-i)(2m-i)$. The summands of $N,E$ have total degrees at most five and four in $i,m$. Summing a power of $i$ up to $m-1$ raises its degree by one. Thus $48N-13mE$ has degree at most six.
- For [the upper trial](lean/SHigh.lean), put $n=m-12$ and $c_{n+j}=(-1)^{n+j}j(12-j)$ for $0\le j\le12$, with earlier entries zero. Eleven nonzero coefficients yield twelve differences, including both boundaries. After squaring, only the weights depend on $m$. Thus $13E-50mN$ has degree at most two.

Seven and three exact evaluations respectively determine all coefficients in the basis $\binom{m-256}{j}$. Both lists are nonnegative with strictly positive constant terms, proving both gaps positive throughout the range. Since both norms are positive, $r<48/(13m)$ and $rk>50m/13$ give the claimed strict bound.

At $m=256$ the script also integrates both squares directly by the factorial moments. It returns quotients $630988/43922483$ and $7182668/7279$ and ends with `PASS`. Their ratio implies $k\ge68688$ at order 511. This extra numerical consequence is separate from the uniform Lean statement, which implies $k\ge68267$ there.

I compared the separate statement export with the matching prefix of the proof export and traced the exported type of `Threshold.history_obstruction` to `Threshold.HistoryObstruction`. This was a source and export review. I did not rebuild Lean or rerun the kernels.
