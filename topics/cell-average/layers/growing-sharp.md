# A fourth-root range by two cancellations

Strengthening of [the growing-layer estimate](growing.md) in the same odd isotropic case. It is independent of the determinant certificates.

**Proposition 1.** Theorem 1 of that note holds with $n^{1/4}$ in place of $n^{1/6}$.

We retain the notation, numbered equations and preliminary lemmas of the earlier note, now with $1\le J\le n^{1/4}$ unless a smaller absolute multiple is specified. The arguments of Lemmas 2, 3 and 5 are unchanged in this range. In Lemma 4 we replace the norm estimates. One gain comes from cancellation in the Legendre expansion of the Chebyshev tests. The other comes from the two neighboring degree sums in (1). They are nearly equal for most columns.

## 1. The right side

We will use

$$
\sum_{\substack{h\le J\\
s\ge h}} |R(s,r)|\lesssim \sqrt J,\qquad
\sum_{\substack{h\le J\\
h\le s<n}} |R(s,r)|\lesssim n^{-1/2}.
\tag{12}
$$

Here and below $h\ge1$ and $s+r=n+2h$ with $s$ positive odd and $r$ nonnegative even.

Write $b_{s,k}$ for the coefficient of $P_{s-2k}$ in $T_s$, and $\alpha_k=[v^k] (1-v)^{1/2}$. At $i=s-2k>0$ one has

$$
b_{s,k}=\frac1{2c_i}\frac{s}{i}\frac{(i)_k}{(i+3/2)_k}\alpha_k,
\qquad
b_{s,k}=\frac{\alpha_k}{2c_s}(1+O(k/s))\quad(k\le s/4),
\tag{13}
$$

where $(a)_j$ is the rising factorial. The estimate follows by bounding the products of consecutive ratios. Here $\alpha_k=(-1/2)_k/k!$ has magnitude $O((k+1)^{-3/2})$.

For the identity in (13), use Rodrigues and integrate by parts $i$ times. The derivative of order $i$ of $T_s$ equals $2^{i-1}s(i-1)![u^{s-i}] (1-2xu+u^2)^{-i}$ by differentiating the Chebyshev generating function. Relative to $s=i$, whose Legendre coefficient is $1/(2c_i)$, this gives $s/i$ times the normalized average of $[u^{2k}] (1-2xu+u^2)^{-i}$ for the weight $(1-x^2)^i$. Its even moments are $(1/2)_l/(i+3/2)_l$. Thus the average is

$$
\frac{(-1)^k(i)_k}{k!}\sum_{l=0}^k(-1)^l\binom kl\frac{(i+k)_l}{(i+3/2)_l}
=\frac{(i)_k(-1/2)_k}{k!(i+3/2)_k}.
$$

For the sum use $\sum_l(-1)^l\binom kl(a)_l/(b)_l=(b-a)_k/(b)_k$, obtained for $0<a<b$ by integrating $(1-t)^k$ against the beta density and then by polynomial continuation.

The proof of Lemma 3 gives

$$
R(s,r)=\sum_{k+l<h} b_{s,k} b_{r,l}(e_{s-2k}+e_{r-2l}),
$$

omitting out-of-range terms. First consider $s,r\ge4J$. Then $s,r\le n$ and

$$
|e_{s-2k}-e_s|\lesssim n^{-3/2} k/s^2,\qquad k<J.
$$

Indeed $H_{n-s}e_s$ changes by $O(n^{-3/2})$ per step of two by the sum formula of Lemma 3. The added term has positive index since the step starts at $s\le n$. The denominator is comparable to $ns$ here and changes by $O(n)$ per step. The analogous estimate holds at $r$.

By (13) replace the factors in the sum by $\alpha_k/(2c_s)$, $\alpha_l/(2c_r)$ and $e_s+e_r$. Since $\sum_{k+l<h}\alpha_k\alpha_l$ equals one for $h=1$ and zero thereafter, these main terms have total absolute sum $O(n^{-1/2})$ by Lemma 3. The error per pair $(s,r)$ is

$$
O\left(n^{-3/2}\sqrt{sr}\thinspace (1/s+1/r)^2\sqrt h\right)
$$

by summing $(k+l)|\alpha_k\alpha_l|$. For fixed $h$, summation over $\min(s,r)\ge4J$ costs $O(n^{-1}\sqrt{h/J})$ by the tail of $\sum_{k\ge4J} k^{-3/2}$.

For $\min(s,r)<4J$ use the absolute estimate of Lemma 3 on the contributions with positive indices of $e$. Summing first for fixed $k,l$ costs $O(\sqrt J/n)$ per $h$ before the factors $(k+1)^{-3/2}(l+1)^{-3/2}$. Indeed the smaller of $s-2k,r-2l$ is below $4J$ and the larger is comparable to $n$. This contributes $O(J^{3/2}/n)=O(n^{-1/2})$ over all layers.

Finally the $e_0$ terms require $r=2l$ and $s>n$. At each fixed $h,l$ their sum is $e_0 b_{2l,l}\sum_{k<h-l} b_{s,k}$. By (13), $\sum_{k<K}\alpha_k=c_{K-1}$ and $K=h-l\le J$,

$$
\left|\sum_{k<K} b_{s,k}\right|
\lesssim\sqrt n(K^{-1/2}+\sqrt K/n)
\lesssim\sqrt{n/K}.
$$

Use $|b_{2l,l}|\lesssim(l+1)^{-3/2}$ and $e_0=O(n^{-1/2})$ and sum the two factors. This proves (12).

## 2. A bound after convolution

Put $\ell=1+\log J$. The last estimate of (5) improves to

$$
\Vert C_i^\ast/D\Vert \lesssim \ell .
\tag{14}
$$

Write $g_p=d_p d_{i-p}/d_i$ on $0\le p\le i$, zero elsewhere, and $S=1+\min(p,|i-p|)$ at $p\ge0$. One has $|g_p|\lesssim\sqrt S$, $|g_p-g_{p-1}|\lesssim S^{-1/2}$ and $|g_p-2g_{p-1}+g_{p-2}|\lesssim S^{-3/2}$. To check the last two, the ratio $d_j/d_{j-1}=1+1/(2j)$ gives first and second differences of $d_j$ of orders $(j+1)^{-1/2}$ and $(j+1)^{-3/2}$. Apply the product rule for finite differences away from the ends and the value bound within two places of them.

The coefficients $a_k$ of $(1-v)^{3/2}$ are $O((k+1)^{-5/2})$ and sum to zero with zero first moment. In their convolution with $g$, replace $g_{p-k}$ by $g_{p-k}-g_p+k(g_p-g_{p-1})$. For $k<S/2$ this is $O(k^2 S^{-3/2})$ and for $k\ge S/2$ it is $O(\sqrt k+k/\sqrt S)$. The output is therefore $O(S^{-1})$. Summing over the first $J$ coefficients gives (14).

## 3. Estimating the exceptional part separately

In addition to $Z,Z_0$ set $Z_1$ equal to the absolute sum of $D_A M$ on $A\ge m$, $1\le h\le J$. Then

$$
Z\lesssim Z_0+J^{3/2} Z_1
$$

by applying $D_B$ there and exchanging. On $A\ge m$ we have $A\ge B$ for $n$ large. Use (6) and subtract $((C_n^\ast)_A-D_A) M$. The two bounds (5), (14), the first bound of (12) and the argument of (8) give

$$
Z_1\lesssim\sqrt J+\left(J^{5/2}/n+\ell^2/\sqrt n\right)(Z_0+J^{3/2}Z_1).
\tag{15}
$$

In particular there is no convolution by $D_B$ on the left side of this estimate.

We now estimate the equation for $N$ on $A,B<m$, $A\ge B$. The reflected term of (7) is absent, even in the preceding entries used when applying $D_B$. The terms using only the portion of $N$ on $A,B<m$ contribute at most

$$
C J^{3/2}\left(n^{-1/2}+(J^{5/2}/n+\ell^2/\sqrt n) Z_0\right)
$$

to the output norm including the right side, by (12) and the same argument as before. The remaining part of the input must have second coordinate at least $m$. This forces $i\le 2J$ as in (9).

For these terms pair $j=n-i$ and $j-2=n-i-2$ at each fixed $i$. In the first coordinate the shifted argument in (7) stays the same. In the second coordinate the locations differ by one, with the same sign of shift as multiplication by $v$ in our convention. The two coefficients have opposite signs. Thus after factoring out $w_{ij}$ the second-coordinate polynomial is

$$
Y_j(v)=C_j^\ast(v)-\frac{d_{j-2}H_j}{d_j H_{j-2}}v C_{j-2}^\ast(v)
=\sum_{p=0}^j\frac{c_p c_{j-p}}{c_j}v^p
+\frac{(2j+1)d_{j-2}}{H_{j-2}d_j}v C_{j-2}^\ast(v).
$$

The last identity is $D_j-D_{j-2}=(2j+1)P_j$. Hence $\Vert Y_j\Vert \lesssim\sqrt J+J^{3/2}/i$ since $j=n-i$ with $i\le2J$.

Here is how the restriction on the input interacts with the two convolutions. Let $N^+$ be $N$ set to zero outside $B\ge m$, and let $F$ be $D_B M$ with the same restriction. Then $N^+=D_A F$ and $\Vert F\Vert =Z_1$ by exchange. In the mixed term first substitute $M=D_A^{-1}D_B^{-1} N^+$, then apply the output convolution $D_B$ from Lemma 4. These operations leave precisely the convolution of $F$ by $(C_i^\ast)_A(Y_j)_B$ at the unreflected location of (7). Translation by a fixed $(i,j)$ commutes with the convolutions. Values preceding (6) with $h\le0$ vanish after this translation since it never increases $h$. On $A<m$ a preceding value with $B<b_0$ also has $h\le0$. Hence there is no boundary term.

Since $\Vert C_i^\ast\Vert \lesssim(i+1)^{3/2}$, the contribution to the absolute sum is at most

$$
C Z_1\sum_{1\le i\le 2J} \frac{(i+1)^{3/2}}{n\sqrt{i+1}}
\left(\sqrt J+\frac{J^{3/2}}i\right)
\lesssim \frac{J^{5/2}}n Z_1 .
$$

This gives

$$
Z_0\lesssim J^{3/2}\left(n^{-1/2}+(J^{5/2}/n+\ell^2/\sqrt n) Z_0\right)
+\frac{J^{5/2}}n Z_1 .
\tag{16}
$$

## 4. The fourth-root range

For $J\le c n^{1/4}$ with a sufficiently small absolute $c>0$, the expression $J^{3/2}(J^{5/2}/n+\ell^2/\sqrt n)$ is at most $c^4+o(1)$. Thus (15) gives $Z_1\lesssim\sqrt J+(J^{5/2}/n+\ell^2/\sqrt n)Z_0$. Substitution in (16) and absorption give

$$
Z_0\lesssim J^{3/2}/\sqrt n+J^3/n .
$$

The argument of (11) now bounds the Gram error by $O(J^2/\sqrt n+J^{7/2}/n)$, which is below $c_\ast/2$ for small enough $c$. This proves the stated strengthening by the same final step as in Theorem 1.
