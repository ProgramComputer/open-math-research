# Positivity through a growing number of extension layers

Supporting theorem for issue 726, at odd half degree and equal weights. This argument is independent of the determinant estimates, the first-layer lemma and all finite degree checks. It does not assert the full quotient criterion.

**Theorem 1.** In the [odd isotropic criterion](../central/criterion.md), put $n=2m-1$ and let $T$ be the quotient functional. There is an absolute $c>0$ such that the product form of $T$ is positive definite on the filtered quotient through degree

$$
n+\lfloor c n^{1/6}\rfloor.
$$

In fact one can use a fixed positive lower bound in the product-orthonormal basis below, for all sufficiently large $n$. Thus the number of new layers proved positive grows without bound. The full criterion needs the filtration through $2n-2$.

The key is to solve the equations for the new moments in cosine coordinates. The main row of the kernel involves $P_{n+1}'$. Its first Fourier coefficients approach those of $(1-v)^{-3/2}$ after scaling. Convolving by this series in both directions reduces the main equation to a single convolution in the other coordinate. Exchange symmetry lets us undo that difference even near the diagonal. A square root of the inverse convolution controls the operator norm of the new moments in the product basis.

## 1. Normalization and the comparison form

All $O$ estimates and inequalities with $\lesssim$ have absolute constants, independent of $1\le J\le n^{1/6}$ and all summation indices. We first take $n$ sufficiently large. Use the spectral value $z=C_n+\delta$ with $C_i=(i+1)(i+2)/2$, $H_i=z-C_i$ and $C_{-1}=C_{-2}=0$. We need only $1\le\delta\le4$. The lower bound follows by testing the univariate endpoint reproducer. For the upper bound use the large-order estimate in Section 2 of the odd criterion, which uses no finite checks.

Write $I$ for normalized integration, $E$ for endpoint averaging on $[-1,1]$, and

$$
\mu=I-E/z,\qquad L=\mu\otimes\mu-z^{-2}E\otimes E .
$$

We use $L$ as an explicit comparison functional in *all* degrees. Only through degree $2n$ does it have to agree with $T$. Write $P_i$ for the Legendre polynomials, $D_i=P_{i+1}'$ and $D_{-1}=D_{-2}=0$. Set

$$
c_i=4^{-i}\binom{2i}i,\qquad d_i=(2i+1)c_i.
$$

By Wallis, $c_i\asymp(i+1)^{-1/2}$ and $d_i\asymp\sqrt{i+1}$. The product reproducer $Q$ of the isotropic criterion is rescaled here to

$$
q=\frac{H_n H_0}{z^2 d_n}Q
=\sum_{i+j=n,n-2}(-1)^{(n-i-j)/2} w_{ij}
\frac{D_i(x)}{d_i}\frac{D_j(y)}{d_j},
\quad
w_{ij}=\frac{d_i d_j H_n H_0}{d_n H_i H_j}.
\tag{1}
$$

Here $i$ is odd, $j$ even and both are nonnegative. The identity follows from successive differences of endpoint reproducers. The term $(n,0)$ has weight one. All others satisfy

$$
w_{ij}\lesssim\frac1{\sqrt{n(i+1)(j+1)}},\quad
\sum_{i<n}w_{ij}\lesssim n^{-1/2},\qquad
\sum_{i\le2J}w_{ij}\lesssim \frac{\sqrt J}{n}.
\tag{2}
$$

Indeed $H_i\gtrsim n(j+1)$ and $H_j\gtrsim n(i+1)$ on these terms. Sum by splitting at $i=n/2$.

We take as basis through degree $n+J$ the products $p_i(x)p_j(y)$ with $i,j<n$ and $i+j\le n+J$, where $p_i$ are orthonormal for $\mu$. These give a basis of the filtered quotient because the reduction to individual degrees below $n$ in the odd criterion preserves the degree bound. For large $n$ the leading dominance needed there follows from (2) itself. With $p_i$ of positive leading coefficient, set $u_i=p_i(1)^2$. The univariate formulas are

$$
u_i=\frac{(2i+1)z^2}{H_i H_{i-2}},\qquad
p_i=\sqrt{\frac{(2i+1)H_{i-2}}{H_i}}
\left(P_i+\frac{D_{i-2}}{H_{i-2}}\right).
\tag{3}
$$

Here the products in the basis use $i<n$. The formula for $u_i$ also applies at $i=n$.

**Lemma 2.** The Gram matrix of $L$ in this basis is at least $c_\ast I$ for an absolute $c_\ast>0$.

In each coordinate parity it is the identity minus the rank-one endpoint form. Its only possible eigenvalue below one equals $1-z^{-2}\sum u_i u_j$, summing over the corresponding basis indices. In the odd-even parity through total degree $n$, with the omitted term $(n,0)$ restored, the normalized sum is one by $Q(1,1)=z^2$. The omitted term $u_n u_0/z^2$ is bounded below by an absolute positive constant by (3). Exchange gives the other odd parity. For the even-even parity, shift the first index up by one and use monotonicity of $u_i$. The exceptional term $(n-1,0)$ before the shift contributes only $O(1/n)$. For the odd-odd parity shift the second index up by one. There is no exceptional term.

For $n<i+j\le n+J$ with $i\ge j$ we have $i>n/2$ and $j\le3n/4$. Formula (3) gives $u_i u_j/z^2\lesssim(j+1)/(n(n-i)^2)$. For fixed $i$ there are at most $J$ entries with $j\le n-i+J$. The added sum including the exchange is $O(J(\log n+J)/n)=o(1)$. This proves the lemma.

## 2. The small right side

Write $T_l$ for the Chebyshev polynomial of the first kind. For $1\le h\le J$, $s+r=n+2h$, $s$ positive odd and $r$ nonnegative even, define

$$
R(s,r)=-L(q T_s(x)T_r(y)).
$$

**Lemma 3.** At each $h$ the sum of $|R(s,r)|$ is $O(1)$. Restricted to $s<n$ the sum is $O(n^{-1/2})$.

Use the positive Legendre coefficients of $q$. Set $e_i=z^{-1}I(q(x,1)P_i(x))$ for odd $i$ and $e_i=z^{-1}I(q(1,y)P_i(y))$ for even $i$, including zero values for $i>n$. The optimizing equation gives

$$
q=\sum_{i+j\le n}(2i+1)(2j+1)(e_i+e_j)P_i(x)P_j(y),
$$

with the same parities as in (1). Thus $H_{n-i}e_i=\sum_{j\le n-i}(2j+1)e_j$ for $i\le n$, taking the opposite parity on the right. Each parity sum through $n$ is $q(1,1)/z=H_n H_0/(d_n z)=O(n^{-1/2})$. Consequently

$$
e_0\lesssim n^{-1/2},\qquad
e_i\lesssim n^{-3/2}/i \quad(i\ge1).
$$

For $i+j\le n$ the pairing $L(q P_i P_j)$ vanishes. For $i+j>n$ with $i$ odd and $j$ even it equals $-e_i-e_j$ by product orthogonality for $I$. In the other parities it vanishes by reflection.

The Legendre coefficient of $P_i$ in $T_{i+2k}$ has absolute value at most $C\sqrt{i+1}(k+1)^{-3/2}$. At $k=0$ use leading coefficients. For $k\ge1$ expand $P_i(\cos\theta)=\sum_{l=0}^i c_l c_{i-l} e^{\mathrm i(i-2l)\theta}$ by its generating function. Using $I(T_{2a})=(1-4a^2)^{-1}$ and pairing $l$ with $i-l$ bounds the coefficient by a constant times

$$
\sqrt{i+1}\sum_{l\le i/2}(l+1)^{-1/2}(k+l)^{-2}
\lesssim \sqrt{i+1}\thinspace k^{-3/2}
$$

by splitting at $l=k$.

Now expand $T_s,T_r$ in Legendre polynomials. For fixed drops $2k,2l$ only $i=s-2k$, $j=r-2l$, $k+l<h$ matter. In summing $\sqrt{(i+1)(j+1)}(e_i+e_j)$ over $i+j=n+2h-2k-2l$, the terms from positive indices cost $O(n^{-1/2})$ since $\sum_{i=1}^n i^{-1/2}=O(\sqrt n)$. The term from $e_0$ costs $O(1)$ and requires $j=0$, hence $s>n$. Summing the two convergent factors $(k+1)^{-3/2}(l+1)^{-3/2}$ proves Lemma 3.

## 3. A finite convolution on the new moments

Use integer coordinates $A,B$ so the frequencies in the two variables are $a=n-1+2A$, $b=n-1+2B$. Their sum is $2n+2h$ with $h=A+B-1$. Write $b_0=1-m$. Define an array on $h\le J$ by

$$
M_{A,B}=2^{-\mathbf1_{a=0}-\mathbf1_{b=0}}(T-L)(T_a(x)T_b(y))
$$

when $A,B\ge b_0$ and $h\ge1$, and by zero otherwise. It is symmetric. The half weight at zero lets us add contributions at a frequency and its reflection while counting zero only once.

For a power series $F(v)$, the subscript $F_A$ acts by backward shifts $M_{A-p,B}$ for its coefficient of $v^p$. Define $F_B$ correspondingly. On this array only $p<J$ can contribute. Let

$$
D(v)=(1-v)^{-3/2}=\sum_{p\ge0} d_p v^p,\qquad
C_i^\ast(v)=\sum_{p=0}^i\frac{d_p d_{i-p}}{d_i}v^p,\qquad
N=D_A D_B M .
$$

The star distinguishes this polynomial from the endpoint number $C_i$. We use the absolute sum norm through the first $J$ coefficients for series, and the absolute sum on $1\le h\le J$ for arrays. Let $Z$ be this norm of $N$ and $Z_0$ its restriction to $A,B<m$. The restriction is the part needed for the Gram matrix, where both cosine frequencies are below $2n$.

**Lemma 4.** For $J\le n^{1/6}$,

$$
Z\lesssim J^{5/2},\qquad
Z_0\lesssim J^{5/2}/\sqrt n+J^{11/2}/n .
\tag{4}
$$

We give the equations and bounds in detail. First,

$$
\Vert D\Vert \lesssim J^{3/2},\quad
\Vert D^{-1}\Vert \lesssim1,\quad
\Vert C_n^\ast-D\Vert \lesssim J^{5/2}/n,\quad
\Vert C_i^\ast/D\Vert \lesssim\sqrt J .
\tag{5}
$$

The inverse series has absolutely summable coefficients by the binomial recurrence. The third estimate follows from $d_{n-p}/d_n=1+O(p/n)$ for $p\le J$. For the fourth, the coefficients of $C_i^\ast$ increase to their midpoint and then decrease, by $d_l/d_{l-1}=1+1/(2l)$. The largest through $p<J$ is $O(\sqrt J)$. Hence $(1-v)C_i^\ast$ has absolute sum $O(\sqrt J)$ there. The remaining factor $(1-v)^{1/2}$ has absolutely summable coefficients.

Work on $A\ge B$, $B\ge b_0$, $1\le h\le J$. Set $s=2A-1$, $r=n-1+2B$ and $B'=2b_0-B$. In particular $s\ge h$ and $s+r=n+2h$. The equations $T(q T_s T_r)=0$ give

$$
(C_n^\ast)_A M=2^{-\mathbf1_{r=0}}R(s,r)-U_{A,B}.
\tag{6}
$$

Here $U$ is a sum over $i<n$ from (1). For each pair $(i,j)$ use the signed weight $(-1)^{(n-i-j)/2}w_{ij}2^{-\mathbf1_{r=0}}$ times the sum of the two entries of $(C_i^\ast)_A(C_j^\ast)_B M$ at

$$
\left(A-\frac{n-i}{2},\ B+\frac j2\right),
\qquad
\left(A-\frac{n-i}{2},\ B'+\frac j2\right).
\tag{7}
$$

To verify this, expand $D_i(\cos\theta)/d_i$ with its generating function. Its frequencies $i-2p$ have coefficients $[v^p]C_i^\ast(v)$. By evenness of the coefficients, multiplying by $T_s$ amounts to taking the frequencies $|s+i-2p|$ with those same coefficients, and likewise in the other variable. A nonpositive first frequency before taking absolute values cannot contribute. Its absolute value plus the other frequency is at most $i-s+j+r\le 2n+2h-2s\le2n$. For the second coordinate add the positive-frequency contributions from $r$ and from $-r$ using coefficient symmetry. This gives (7), including the half weight for a zero output frequency. For the pure term $(n,0)$ the reflected entry is zero unless $r=0$, when the two entries agree. Division by two on that line proves (6).

Substitute $M=D_A^{-1}D_B^{-1}N$ in $U$. Both shifts (7) are injective in $(A,B)$ and neither increases $h$. Therefore (2) and (5) give

$$
\Vert U\Vert \lesssim J Z/\sqrt n.
\tag{8}
$$

On the restricted part $A,B<m$ the reflected term is absent. Indeed $s<n$ implies $r>2h$, and reflection in (7) reduces $h$ by at least $r$. For the unreflected term, only the second coordinate can reach $m$. This requires $B\ge1$, hence $B\le J$, and $j\ge2m-2B$ so $i\le2J$. By the last sum in (2), the restricted bound becomes

$$
\Vert U\Vert _0\lesssim J Z_0/\sqrt n+ J^{3/2}Z/n .
\tag{9}
$$

Now subtract the error $((C_n^\ast)_A-D_A)M$ on the right of (6) and apply $D_B$. This gives exactly $N$ on the left. This step uses (6) only at entries with the same $A$ and smaller or equal $B$, so the inequality $A\ge B$ is preserved. Values with $B<b_0$ or $h\le0$ are set to zero on both sides. Exchange gives the other half of $N$. By Lemma 3, (5) and (8),

$$
Z\lesssim J^{3/2}\left(J+(J/\sqrt n+J^{5/2}/n) Z\right).
$$

The coefficient of $Z$ on the right tends to zero for $J\le n^{1/6}$. This proves the first bound of (4). Repeating on $A,B<m$ with (9) gives

$$
Z_0\lesssim J^{3/2}\left(J/\sqrt n+(J/\sqrt n+J^{5/2}/n) Z_0+J^{3/2}Z/n\right).
$$

In estimating the error here $D_A^{-1}D_B^{-1}$ never leaves the restricted part. Absorbing and using the first bound proves Lemma 4.

## 4. The square root of the inverse series

We transfer the moment estimate to the product-orthonormal basis. Write $p_i(\cos\theta)=\sum_l b_{i,l}e^{\mathrm i(i-2l)\theta}$ and

$$
u_{i,l}=[v^l] (1-v)^{3/4}\sum_{p=0}^i b_{i,p}v^p .
$$

Here $u_{i,l}$ denotes a filtered Fourier coefficient, distinct from the squared endpoint $u_i$ in Section 1. Define a matrix $V$ by putting $u_{i,l}$ in row $i-2l$, column $i$, $0\le l<J$, $0\le i<n$, with zero elsewhere. Rows may have negative indices.

**Lemma 5.** The Euclidean operator norm of $V$ is $O(J^{1/4})$. Restricted to columns $i\le3n/4$ it is $O(1)$.

By (3), up to a bounded scalar in each column, the polynomial with coefficients $b_{i,p}$ is

$$
\sum_{p=0}^i \frac{c_p c_{i-p}}{c_i}v^p
+\frac{d_{i-2}}{c_i H_{i-2}}v C_{i-2}^\ast(v),
$$

with the second term omitted for $i<2$. The scalar is bounded since $H_{i-2}/H_i=O(1)$ for $i<n$. For the first term the filtered coefficient at $l$ is

$$
O\left((1+l)^{-5/4}+(1+|i-l|)^{-5/4}\right).
\tag{10}
$$

Indeed put $g_p=c_p c_{i-p}/c_i$ on $[0,i]$ and zero outside. With $R=1+\min(l,|i-l|)$, one has $|g_l|\lesssim R^{-1/2}$ and $|g_{l-k}-g_l|\lesssim k R^{-3/2}$ for $0\le k<R/2$ by the ratios of $c_p$. On any interval of length $K\ge1$, the sum of $|g_p|$ is $O(\sqrt K)$ by splitting at $i/2$. The coefficients $a_k$ of $(1-v)^{3/4}$ sum to zero and satisfy $|a_k|\lesssim(k+1)^{-7/4}$ by the binomial recurrence. Thus in $\sum a_k(g_{l-k}-g_l)$ the terms $k<R/2$ cost $O(R^{-5/4})$. For larger $k$ use dyadic intervals $K\le k<2K$ and the interval sum bound to obtain the same order. This proves (10). In each column the bound has bounded sum. In each row $r=i-2l$ it also has bounded sum because $i-l=r+l$. The operator norm is bounded by the geometric mean of the maximum row and column absolute sums.

The prefactor of the second term is $O(1/(n-i))$. For $i\le3n/4$ the crude coefficient bound $O(\sqrt J/n)$ after filtering gives row and column sums $O(J^{3/2}/n)$. For $i>3n/4$ the filtered coefficient of $C_{i-2}^\ast$ at $l<J$ is $O((l+1)^{-1/4})$. To see this, the unfiltered coefficient is $O(\sqrt{l+1})$ and its first difference is $O((l+1)^{-1/2})$ by the ratios of $d_l$. Use the same zero-sum argument, splitting at $(l+1)/2$. Hence these columns of the second term have sum of squared entries bounded by

$$
C\sum_{i<n}\frac{1}{(n-i)^2}\sum_{l<J}(l+1)^{-1/2}
=O(\sqrt J).
$$

Their operator norm is at most the square root of this bound. This proves Lemma 5.

## 5. Completion of the estimate

Restrict $V\otimes V$ to columns $i+j\le n+J$. Its norm is $O(J^{1/4})$, since at most one of $i,j$ exceeds $3n/4$. Split the columns according to which of $i,j$ is below or equal to that threshold and use Lemma 5.

Define $K$ on the rows $(r,s)$ of this tensor matrix by

$$
K_{rs,uv}=N_{(r+u-n+1)/2,(s+v-n+1)/2},
$$

with zero for nonintegral indices or outside $A,B<m$, $1\le h\le J$. Its norm is at most $Z_0$, since every row and column uses a subset of the entries with no repetition. The Gram matrix difference between $T$ and $L$ in our basis is exactly

$$
4(V\otimes V)^{\mathsf T} K(V\otimes V)
\tag{11}
$$

on the stated columns. To see this, first expand the products of $p_i$ in cosine coordinates. Only frequencies of absolute sum above $2n$ contribute. Neither coordinate can then vanish because each is at most $2n-2$ in absolute value. Thus one can sum only over the positive quadrant with factor four by reflection symmetry of the Fourier coefficients. The corresponding entries of $M$ have no half weights. Substitute $M=D_A^{-1}D_B^{-1} N$ and split $(1-v)^{3/2}$ into two factors $(1-v)^{3/4}$ for the two polynomials in each coordinate. The drops in the frequency indices only decrease the sum. Drops of $2J$ or more cannot contribute, since the largest sum before dropping is $2n+2J$. This proves (11).

By (4), (11) has norm

$$
O\left(J^3/\sqrt n+J^6/n\right).
$$

Take $J=\lfloor c n^{1/6}\rfloor$ with $c>0$ sufficiently small. This norm is below $c_\ast/2$ by Lemma 2, proving strict positivity for all sufficiently large $n$. Decrease $c$ if needed so $J=0$ at all remaining orders, where the assertion follows from the square bound and the known two null relations. For $n=1$ the quotient consists of constants. For $n\ge3$, [the small-order argument](check/growing-review.md#6-optional-clarification-at-small-orders) proves that the leading forms are coprime and hence that $T$ exists, without any finite checks. The theorem gives no explicit value of $c$.

**Remaining obstacle.** The absolute sums in (8) and the growth estimate for $D_B$ ignore cancellation in the coupled equations. The theorem proves no positivity near the last layers $2n-O(1)$ or at unequal weights.

### Algebra check

With Python 3 and assertions enabled, run `python3 growing_checks.py`. The script uses only the standard library. It checks (6), (7) and (11) against direct reduction of monomials at $(n,J)=(7,4),(11,5)$. To test these identities with rational arithmetic it sets $z=C_n+2$ and replaces the subtracted corner mass $1/z^2$ by $1/Q(1,1)$, which retains the annihilation identity and does not change the algebra of the three formulas. It uses unnormalized columns of (3) in both sides of (11). The expected two lines report 22 equations and 122 Gram entries, then 39 equations and 703 Gram entries. The test does not check the estimates or the theorem.
