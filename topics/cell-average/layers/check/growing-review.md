# Independent review of positivity through a growing number of layers

**Agent-assisted mathematical review, 26 December 2026. Pass for Theorem 1.** I checked the extension from the odd isotropic criterion, including the dependence on $J$, the two reflections, the zero frequencies, the support of the finite convolutions and the operator norms. I found no substantive error. The result gives an absolute $c>0$ and positivity through $n+\lfloor c n^{1/6}\rfloor$ for odd half degree $n$ at equal weights. For sufficiently large $n$ the asserted uniform lower bound holds in the specified basis. The proof does not give a numerical $c$ or reach degree $2n-2$ in general. There is no Lean or Rocq check.

The original question and the filtration are identified in the [first-layer review](review.md). This review concerns the separate growing-layer argument. It uses no assumption that the first extension layer has already been proved positive. Section 6 below gives an optional argument to remove even an indirect dependence on the earlier finite checks for the existence of $T$ at small orders.

## 1. Basis and a uniform lower bound

Let $C_i=(i+1)(i+2)/2$, $H_i=z-C_i$. For $0\le i<n$,

$$
H_i=\delta+(n-i)(n+i+3)/2\asymp n(n-i).
$$

The comparison constants are absolute for $1\le\delta\le4$ and large $n$. The odd criterion gives this upper bound for all $m\ge100$ without any finite checks. The trial $P_{n+1}'$ gives the lower bound since the second boundary contributes one more unit to the univariate ratio.

In one parity the endpoint kernel through degree $i$ is $zD_i/H_i$. Expand the successive differences in its first coordinate against the full permitted kernel in the second coordinate. The positive terms have $i+j=n$ and the negative ones have $i+j=n-2$, with the same denominators after reindexing. This gives exactly (1). As $D_i$ has leading coefficient $2^i d_i$, the top relative coefficients are $w_{ij}$. Away from $(n,0)$, both indices are below $n$ and $n-i\gtrsim j+1$, $n-j\gtrsim i+1$. Together with the Wallis estimates these imply

$$
w_{ij}\lesssim n^{-1/2}(i+1)^{-1/2}(j+1)^{-1/2}.
$$

There are only two diagonals. Their total is $O(n^{-1/2})$, and on $i\le2J$ each term is $O(1/(n\sqrt{i+1}))$. This verifies both sums in (2). In particular the required pure-term dominance follows for all sufficiently large $n$. Reduction preserves total degree and each product change of basis is triangular with nonzero diagonal. The product basis is orthonormal for $\mu\otimes\mu$.

For the low part of Lemma 2, the omitted corner contribution is

$$
\frac{u_nu_0}{z^2}=
\frac{(2n+1)z}{\delta(\delta+2n+1)H_0}.
$$

This is bounded below uniformly. In contrast $u_{n-1}u_0/z^2=O(1/n)$. The shifts of the even-even and odd-odd blocks are injective into the odd-even block. Only $(n-1,0)$ maps to the omitted term. Monotonicity of $u_i$ follows from the increasing numerator and decreasing positive denominators of (3). Thus all four low blocks have a common positive lower bound. In the extra band let $k=n-i$, $i\ge j$. Then $k<j\le k+J$ and $j\le3n/4$. The added endpoint mass is at most an absolute constant times

$$
\frac Jn \sum_{k=1}^{n}\frac{k+J+1}{k^2}
=O\left(\frac{J\log n+J^2}{n}\right).
$$

This tends to zero uniformly on the entire range $1\le J\le n^{1/6}$. No positivity of high-degree univariate moments was used.

## 2. Right-hand sides

The univariate orthogonal increments through $n$ in (3) have nonnegative Legendre coefficients and positive endpoint evaluations. This justifies positivity of the coefficients of $q$ despite the signs in (1). Testing the optimizing equation with $P_i(x)P_j(y)$ in the specified odd-even parity gives the coefficient $(2i+1)(2j+1)(e_i+e_j)$ through degree $n$. For $i+j>n$ the area term vanishes and the two boundaries give $-e_i-e_j$. The parity restriction is essential in both statements and is satisfied by every drop from $s,r$ in Lemma 3.

Setting the other coordinate to one gives the two scalar equations for $H_{n-i}e_i$. The full weighted sum of each parity is $q(1,1)/z=O(n^{-1/2})$, and $H_{n-i}\gtrsim ni$ for $1\le i\le n$. This gives the stated bounds, including the exceptional $e_0$ separately.

For $k\ge1$ the Legendre coefficient is $(2i+1)I(P_iT_{i+2k})$. The two averages arising on multiplication are $(1-4(k+l)^2)^{-1}$ and $(1-4(k+i-l)^2)^{-1}$. Pairing the indices and splitting the sum at $l=k$ bounds it by $O(\sqrt{i+1}\thinspace k^{-3/2})$. At $k=0$ leading coefficients give the same bound with $1+k$ in place of $k$. For each fixed pair of drops the contribution from positive indices is $O(n^{-1}\sum_{i=1}^n i^{-1/2})$. The only exceptional term is $j=0$ with $i>n$, requiring $s>n$. Both drop series are absolutely summable. In particular no factor $J$ is lost until the sum over the $J$ different values of $h$.

## 3. Reflections, shifted domains and absorption

All series calculations can take place modulo $v^J$ in each variable. A backward step of size $p$ reduces $h$ by $p$. Any step or combination of steps of total size at least $J$ is zero on the specified support. Multiplication, associativity and inversion therefore hold on the whole strip, with zero extension below the axes and below $h=1$. The positive series $D$ has absolute sum $O(J^{3/2})$ and $D^{-1}$ has bounded absolute sum. For $p<J$, the product of the $d$-ratios gives $d_{n-p}/d_n=1+O(p/n)$ uniformly. Summing against $d_p$ gives the $J^{5/2}/n$ error. The coefficients of $C_i^\ast$ are unimodal and at most $d_p$ for $p\le i$. Hence their first $J$ terms have total variation $O(\sqrt J)$ including any jump to zero. The remaining factor $(1-v)^{1/2}$ is absolutely summable. These arguments give (5), also at $i=0,1$.

On $A\ge B$, $s-h=A-B\ge0$. If $s+i-2p\le0$, its absolute value plus the largest possible second frequency is at most $i-s+j+r\le2n$. This also handles the diagonal equality case. Hence reflection of the first frequency never contributes. For the second frequency, the negative part of $r+j-2l$ becomes the positive part of $-r+j-2(j-l)$ with the same coefficient. Zero outputs occur twice across these two lists and receive half weight in each. The reflected input $B'=2b_0-B$ is the index for $-r$. For $(n,0)$ the reflected list contributes only on $r=0$, when it duplicates the first list. Dividing the whole equation on that line by two gives exactly the normalization in (6), (7). The sign is positive on $R$ because $(T-L)(qT_sT_r)=-L(qT_sT_r)$.

For each pair of indices and each shift in (7), the new $h$ is respectively

$$
h-(n-i-j)/2,\qquad h-(n-i-j)/2-r.
$$

Neither increases the strip level. Each shift is injective as a map of the observation indices, including the reflected shift. The two shifts may coincide or overlap. Bounding their absolute sums separately costs only a factor two. Inverting $D$ on both coordinates of the full array first, the product of the two series norms is $O(J)$. The full weight sum thus gives (8).

For $A,B<m$ on the same half strip, $s<n$ and $r>2h$. This kills the reflected part entirely. The first shifted coordinate is still below $m$. The second can reach $m$ only for $j\ge2m-2B$, forcing $1\le B\le(h+1)/2\le J$ and $i\le2B-1$. The total weight of those pairs is $O(\sqrt J/n)$. Their cost is at most $O(J^{3/2}Z/n)$. All other pairs stay inside the restriction under both inverse convolutions. This verifies (9).

Applying $D_B$ uses only earlier entries at the same $A$, always preserving $A\ge B$. At $B<b_0$ or $h\le0$ the entire equation for $D_AM$ must be extended by zero, as the draft specifies. It would be inappropriate to continue the formula for a reflected forcing term past that edge. Exchange recovers the other half of $N$ at a factor at most two in the sum norm. The two absorption coefficients are bounded by an absolute constant times

$$
J^{5/2}/\sqrt n+J^4/n\le n^{-1/12}+n^{-1/3}.
$$

The estimate is uniform even at the largest allowed $J$. After absorption one obtains $Z=O(J^{5/2})$ and $Z_0=O(J^{5/2}/\sqrt n+J^3 Z/n)$. This is exactly (4).

## 4. Filtered basis and the Gram matrix

In (3) the column scalar removed before the Fourier expansion is $c_i\sqrt{(2i+1)H_{i-2}/H_i}=O(1)$ for all $i<n$. This includes the columns next to $n$. The second summand has a one-step shift because $D_{i-2}$ starts at frequency $i-2$. Its prefactor is $O(1/(n-i))$.

For the first summand, write $g_p=c_pc_{i-p}/c_i$ on its support, zero elsewhere. On either half of $[0,i]$ it is bounded by a constant times one over the square root of one plus the distance to the nearer endpoint. Therefore every interval of $K$ consecutive integers has absolute sum $O(\sqrt K)$. For $R=1+\min(l,|i-l|)$, the short differences with $k<R/2$ are $O(kR^{-3/2})$ by the ratios of adjacent $c_p$. When $l>i$ both terms of such a difference vanish. Thus the estimate survives the right-hand cutoff, including $l>i$ in short columns.

Use the full zero sum of the coefficients of $(1-v)^{3/4}$, extending $g$ by zero. The short differences cost $O(R^{-3/2}\sum_{1\le k<R/2} k^{-3/4})=O(R^{-5/4})$. On a dyadic interval starting at $K\gtrsim R$, the $g_{l-k}$ part costs $O(K^{-7/4}\sqrt K)$ and the $g_l$ part costs $O(K^{-3/4}R^{-1/2})$. Their sums give (10). At fixed row $r=i-2l$ the two summable terms involve $l$ and $|r+l|$ and each index occurs at most twice. At fixed column use $l$ and $|i-l|$. Both absolute sums are bounded, hence so is this operator norm.

For $i\le3n/4$ the second summand contributes row and column sums $O(J^{3/2}/n)$. For $i>3n/4$ and $l<J$, the opposite index $i-2-l$ is of order $n$. Consecutive unfiltered coefficients differ by $O((l+1)^{-1/2})$. Splitting the zero-sum calculation at $(l+1)/2$ costs $O((l+1)^{-1/2}(l+1)^{1/4})$ on the short side and $O(\sqrt{l+1}(l+1)^{-3/4})$ on the tail. The shift by one does not change the bound. Squaring and summing with $(n-i)^{-2}$ gives $O(\sqrt J)$ for the squared Frobenius norm. Taking the square root proves Lemma 5.

Split the allowed tensor columns into those with $i\le3n/4$ and the remainder, where necessarily $j\le3n/4$. Each is a restriction of a tensor product with one bounded factor, so their combination has norm $O(J^{1/4})$. The row and column maps into $N$ in the definition of $K$ are injective on the valid parity indices, giving the operator norm bound $Z_0$.

Before filtering, each coordinate of a product has absolute frequency at most $2n-2$. In the high part both coordinates are nonzero, so the four sign quadrants have equal coefficients. The factor four is exact. For the positive quadrant one may substitute $M=D_A^{-1}D_B^{-1}N$. Every drop lowers the total, so a term cannot enter that quadrant from a nonpositive coordinate. A drop that reaches a nonpositive coordinate also makes the total at most $2n$. Thus there is no missing alias or additional half weight in (11). Splitting the two inverse factors between the two polynomials in each coordinate is exact. Retaining negative individual rows in $V$ matters, since two individual frequencies may sum to a positive one. If even one coefficient index is at least $J$, the total after dropping is at most $2n$. This proves the truncation and (11).

The final norm is bounded by $O(J^{1/2}Z_0)=O(J^3/\sqrt n+J^6/n)$. With $J=\lfloor c n^{1/6}\rfloor$ this is at most $C(c^3+c^6)$ with an absolute $C$. The previous absorption threshold was uniform for $0<c\le1$, so taking $c$ smaller to handle the finitely many lower orders introduces no circular dependence.

## 5. Exact algebra checks

I ran the supplied checker and independently implemented [coefficient checks](growing-identities.py). The independent test orthogonalizes Chebyshev polynomials with the exact univariate moment form, builds the product reproducer directly, and verifies the low moment annihilation with the rationally adjusted corner mass. It treats the high even-even Chebyshev moments as independent formal variables, without identifying a variable with its exchange. It compares the coefficient of every such variable on both sides of the moment expansion underlying (6), (7) and in the Gram transformation (11). This tests the reflected contributions and the zero axes even without special cancellations that the actual moments might have.

Run from the review folder with Python 3.10 or newer and assertions enabled. I used Python 3.13.5. Both scripts need only the standard library.

```sh
python3 -B growing-identities.py
python3 -B ../growing_checks.py
```

The first script checks every ordered pair of product columns whose total degree exceeds $2n$, including those annihilated by parity. The last column counts the nonzero coefficient vectors. The original checker reproduced the rows for $(7,4)$ and $(11,5)$, counting the nonzero pairs.

| $n$ | $J$ | Trial $\delta$ | Equations | Rows with an axis term | Ordered pairs | Nonzero |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 1 | 3 | 1 | 5 | 1 |
| 5 | 3 | $3/2$ | 13 | 4 | 122 | 26 |
| 7 | 4 | 2 | 22 | 6 | 570 | 122 |
| 11 | 5 | 2 | 39 | 9 | 3135 | 703 |
| 13 | 8 | $31/10$ | 76 | 20 | 8820 | 2052 |

These rational tests concern the finite identities. The proof of the uniform estimates is separate. Some test values of $J$ deliberately exceed $n^{1/6}$.

## 6. Optional clarification at small orders

For $J=0$, once $T$ is defined, positivity on the required filtration follows from the ordinary square bound with the two null vectors. The earlier odd criterion used finite checks when establishing coprimality at small orders. If the claim of independence from all finite checks is intended to include the construction of $T$, the following elementary argument suffices. It uses the geometric moment idea from the first-layer interpolation argument, without invoking that theorem or either polynomial certificate.

At the spectral trial $z=C_{n+1}=(2m+1)(m+1)$, let $j=m-i$. The summand indexed by $i$ in the odd spectral equation becomes

$$
r_i=\frac{(4i-1)(2m+1)(m+1)(j+1)}
{(m+i+1)(2j+3)(m+i)i(4m-2i+3)}.
$$

Here $(4i-1)/i<4$ and $(j+1)/(2j+3)<1/2$. Also $(m+i)(4m-2i+3)=4m^2+2i(m-i)+3(m+i)>2m(2m+1)$. Therefore $r_i<1/m$ for every $i$ and the actual root satisfies $z<C_{n+1}$. Write it as $C_{n+e}$ with $0<e<1$.

For $0\le s\le n$, the symmetric weights $d_s d_{n-s}/(H_sH_{n-s})$ are proportional to $B_sB_{n-s}$ with

$$
B_s=\frac{\Gamma(s+3/2)}{\Gamma(s+2)}
\left(1+\frac{1-e}{s+e}\right)\frac{1}{n+e+s+3}.
$$

The beta integral and ordinary power integrals realize $B_s$ as moments of a finite atomless measure on $(0,1)$. Ordering two independent variables by size and using their ratio represents the symmetric weights as an integral of $t^s+t^{n-s}$ against a positive measure there.

Put $d=m-1$ and $f(w)=\sum_{l=0}^d w_{n-2l,2l}w^l$. For a geometric integrand its polynomial on $|w|=1$, $w\ne1$, is

$$
A-B/w+w^d(C-Dw),\qquad
(A,B,C,D)=
\frac{(1+t^{2d+5},t^2+t^{2d+3},t+t^{2d+4},t^3+t^{2d+2})}{|1-t^2w|^2}.
$$

The entries may be integrated at each such $w$. They satisfy $B>D$ and $A-B>C-D>0$, giving $|A-B/w|>|C-Dw|$. The same dominance holds along the straight homotopy from $f$ to the constant one. At $w=1$ the polynomial is positive throughout. By the argument principle $f$ has no zero on the closed disk. The top form is proportional to $x^n f(y^2/x^2)$ and so cannot vanish for $|x|\ge|y|$ with $x\ne0$. Exchange gives coprimality. Standard cancellation of highest terms now constructs the quotient functional without small-order computations. At $n=1$ the quotient consists of constants.

For readability I recommend stating that every occurrence of $-e_i-e_j$ assumes odd-even parity and distinguishing the large-order estimates from the small-order existence of $T$. The numerical value of $c$ remains unspecified.

Reviewed SHA-256 digests follow.

```text
ad2c8a4144fe0e0eaad0c5b59249a322688cb711ffe9bd82ea18238aa45d1b5c  growing.md
387e5ddfab0f732d164fde7b3a2e177dcba8b86fe872512ea46228fde40f1c93  growing_checks.py
```
