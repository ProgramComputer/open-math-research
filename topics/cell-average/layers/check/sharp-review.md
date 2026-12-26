# Independent review of the fourth-root range

**Agent-assisted mathematical review, 26 December 2026. Pass for the corrected Proposition 1.** For odd $n$ and equal directional weights there is an absolute $c>0$ such that the quotient product form is positive definite through degree $n+\lfloor c n^{1/4}\rfloor$. The proof gives a uniform lower bound in the specified product basis for all sufficiently large $n$. It leaves $c$ unspecified, and does not establish positivity through the entire quotient in general. No Lean or Rocq verification is claimed.

I found a coefficient error in the first version of the formula for $Y_j$. The author replaced $2j-1$ by $2j+1$ after I reported it. I checked the corrected text and independently verified its finite identities. The correction preserves the claimed bounds. I found no remaining substantive gap.

This is a supplement to the [review of the growing-layer proof](growing-review.md). References to numbered equations follow the two drafts. The original conjecture and the scope of the quotient reduction are recorded in the [first-layer review](review.md).

## 1. Earlier estimates in the enlarged range

Take $1\le J\le n^{1/4}$ and $n$ sufficiently large. The estimates that precede the absorption in the earlier proof remain uniform. In particular $2J=o(n)$, and the mass added in Lemma 2 is bounded by $O(J(\log n+J)/n)=o(1)$. The coefficient and endpoint bounds of Lemma 3 only need $n+2J=O(n)$. In Lemma 5 the low-column cost $O(J^{3/2}/n)$ is still bounded, and the high-column estimate uses only that $i-2-l\asymp n$ when $i>3n/4$ and $l<J$. The tensor restriction still places one coordinate below or at $3n/4$. All aliasing, zero-frequency and truncation arguments for (6), (7) and (11) use the support inequalities and remain valid. The earlier proof's absorption is replaced here by (15) and (16).

## 2. The stronger right-hand side estimate

The derivative in the proof of (13) follows from $T_s'=sU_{s-1}$ and repeated differentiation of the generating function of $U$. In Rodrigues' formula the first $i$ integrations by parts have zero boundary terms because $(1-x^2)^i$ has zeros of order $i$ at both endpoints. The leading Legendre coefficient for $s=i>0$ is $1/(2c_i)$. Relative to this coefficient the derivative prefactor is $s/i$.

In the average of $[u^{2k}] (1-2xu+u^2)^{-i}$ the term with $x^{2l}$ before averaging is

$$
\frac{(-1)^{k-l}(i)_{k+l}2^{2l}}{(2l)!(k-l)!}x^{2l}.
$$

Using the stated beta moments and $(2l)!=4^ll!(1/2)_l$ gives exactly the finite sum in the draft. The beta-integral identity extends in its upper parameter by polynomial identity after clearing the fixed denominator. Here $(3/2-k)_k=(-1)^k(-1/2)_k$, which verifies the sign in (13). For $k\le s/4$ one has $i\ge s/2$. The consecutive ratios for $c_s/c_i$ and the $k$ factors of $(i)_k/(i+3/2)_k$ have logarithms summing to $O(k/s)$, while $s/i=1+O(k/s)$. This proves the uniform approximation, including $k=0$.

The $i=0$ case, excluded from (13), is handled by $b_{2l,l}=1/(1-4l^2)$.

For $s,r\ge4J$, their sum $n+2h$ forces both to be below $n$. Write $A_s=H_{n-s}e_s$. A step from $s$ to $s-2$ adds to $A_s$ precisely $(2(n-s+2)+1)e_{n-s+2}$, of order $O(n^{-3/2})$. The added index is positive. A possible $e_0$ in the earlier sum cancels. The denominator is comparable to $ns$ throughout the $k<J$ steps, with increments $O(n)$, and $A_s=O(n^{-1/2})$. Thus the change per step is

$$
O\left(\frac{n^{-3/2}}{ns}+\frac{n^{-1/2}n}{n^2s^2}\right)
=O(n^{-3/2}/s^2).
$$

This also holds for $r$. Substitution in the Legendre sum gives the main term with $\sum_{k+l<h}\alpha_k\alpha_l$. The generating function of the convolution is $1-v$, so the partial sum vanishes for $h>1$. At $h=1$ the sum of the main terms is $O(n^{-1/2})$ by the positive-index part of Lemma 3.

For the error, $e_s+e_r\lesssim n^{-3/2}(1/s+1/r)$, the coefficient errors cost $O(k/s+l/r)$ relatively, and the endpoint errors cost $O(n^{-3/2}(k/s^2+l/r^2))$ absolutely. The other coefficients are bounded by $O(\sqrt{sr}|\alpha_k\alpha_l|)$ in product. Since $\sum_{k+l<h}(k+l)|\alpha_k\alpha_l|=O(\sqrt h)$, the stated pairwise error follows. At fixed $h$, put $t=\min(s,r)$. The bound is $O(n^{-1}t^{-3/2}\sqrt h)$ and each $t$ occurs at most twice. Summing for $t\ge4J$ and then $h\le J$ gives $O(J/n)$.

If $\min(s,r)<4J$, the smaller remaining index after the drops is at most $4J$ and the larger is comparable to $n$. At fixed drops and $h$, a positive smaller index $t$ costs $O(n^{-1}t^{-1/2})$ before the two summable drop factors. If $t=0$ the larger index exceeds $n$ and contributes no positive-index term. The complete positive-index edge cost is $O(J^{3/2}/n)=O(n^{-1/2})$ uniformly.

The exceptional term requires $r=2l$ and $s=n+2K$ with $K=h-l\ge1$. Its sum over $k<K$ exploits $\sum_{k<K}\alpha_k=c_{K-1}$ from division by $1-v$. The approximation errors contribute at most $O(\sqrt n\sqrt K/n)$, so the partial sum of $b_{s,k}$ is $O(\sqrt{n/K})$. The remaining absolute sum is bounded by a constant times

$$
\sum_{l+K\le J,\ K\ge1}(l+1)^{-3/2}K^{-1/2}=O(\sqrt J).
$$

None of it reaches $s<n$. This proves both claims in (12).

## 3. The logarithmic series bound

The finite differences of $d_j$ can be seen from the generating functions $(1-v)D=(1-v)^{-1/2}$ and $(1-v)^2D=(1-v)^{1/2}$. Their coefficients are $O((1+j)^{-1/2})$ and $O((1+j)^{-3/2})$. For the product $g_p=d_pd_{i-p}/d_i$ this gives the two difference bounds by the product rule. For example, away from the ends the mixed second-difference term is at most an absolute constant times $1/\sqrt{(p+1)(i-p+1)(i+1)}=O(S^{-3/2})$. Within two positions of the ends use bounded values. Past $p=i+2$ both differences vanish. This treats the zero extension, including short polynomials.

Both moments of the sequence $a_k=[v^k] (1-v)^{3/2}$ used for cancellation converge absolutely, and their sums vanish by evaluating the series and its derivative at one. The short-range Taylor remainder is $O(k^2 S^{-3/2})$ since the intervening distances to the ends are comparable to $S$. In the long range, the distance function changes by at most $k$, so $|g_{p-k}|\lesssim\sqrt{S+k}$ on the support. This gives the claimed long-range bound. The three sums are bounded by

$$
C\left(S^{-3/2}\sum_{1\le k<S/2}k^{-1/2}
+\sum_{k\ge S/2}k^{-2}
+S^{-1/2}\sum_{k\ge S/2}k^{-3/2}\right)
=O(S^{-1}).
$$

Each integer distance occurs at most three times in the first $J$ positions and $S\le J$ there. This gives (14) uniformly for every $i$.

## 4. Projection and cancellation in the mixed terms

The part of $N$ on $A\ge m$ is bounded in absolute sum by $\Vert D\Vert Z_1$ because the $B$ shifts preserve $A$. Exchange gives the other part outside $Z_0$. The two large coordinates cannot occur together since $A+B\le J+1<2m$. On $A\ge m$ the moment equation applies directly, without applying $D_B$ to its forcing term. Bounds (12), (14), the $O(J^{5/2}/n)$ error for $C_n^\ast-D$ and the full weight sum $O(n^{-1/2})$ give exactly (15).

For the restricted upper half $m>A\ge B$, every contributing predecessor $(A,B-p)$ has $h'=h-p\ge1$ and $r'=n+2h'-s>2h'$. Thus the reflection vanishes and the $r'=0$ normalization is absent. A predecessor with $B-p<b_0$ has $h'\le0$ automatically. The main series error and inputs with both coordinates below $m$ satisfy the first bound in (16) by (12), (14). An input with first coordinate at least $m$ is impossible because the first translated coordinate is at most $A$. A second coordinate at least $m$ forces $j\ge2m-2B$ and $i\le2J$, as in the earlier argument.

For such odd $i$, $j=n-i\asymp n$ and both terms $(i,j),(i,j-2)$ exist. Their weights have ratio $d_{j-2}H_j/(d_jH_{j-2})$ in magnitude. The common first shift is $-j/2$, and the second shift drops by one for $j-2$. This produces the negative $vC_{j-2}^\ast$ term in $Y_j$. For the expansion after cancellation use

$$
H_{j-2}-H_j=C_j-C_{j-2}=2j+1.
$$

The draft originally used $2j-1$ for this difference. The corrected identity is

$$
Y_j(v)=\sum_{p=0}^j\frac{c_pc_{j-p}}{c_j}v^p
+\frac{(2j+1)d_{j-2}}{H_{j-2}d_j}vC_{j-2}^\ast(v).
$$

Indeed $D_j-D_{j-2}=(2j+1)P_j$. For $p<J$ the ratio $c_{j-p}/c_j$ is bounded and $H_{j-2}\gtrsim n(i+2)$. The two absolute sums are therefore $O(\sqrt J)$ and $O(J^{3/2}/i)$.

The order of projection matters. Let $\Pi$ cut to $B\ge m$ and define $F=\Pi D_BM$. Then $\Pi N=D_AF$, because only the $A$ convolution is commuted with the projection. In particular

$$
D_A^{-1}D_B^{-1}\Pi N=D_B^{-1}F.
$$

The output $D_B$ cancels this inverse after the fixed translation by $(-j/2,j/2)$. That translation preserves $h$, and the second term of the pair further reduces $h$ by one. Entries extended by zero at $h\le0$ stay zero. The bound on predecessors above rules out another boundary at $B=b_0$. No commutation of $\Pi$ with $D_B$ is required. The remaining convolution is exactly $(C_i^\ast)_A(Y_j)_B F$ at the translated argument. By exchange $\Vert F\Vert =Z_1$.

The first-coordinate series has absolute sum $O((i+1)^{3/2})$, by summing $d_p$ through $i$. With the weights from (2), the total mixed coefficient is bounded by a constant times

$$
\frac1n\sum_{1\le i\le 2J}(i+1)(\sqrt J+J^{3/2}/i)
=O(J^{5/2}/n).
$$

This proves the last term in (16).

## 5. Closing the two bounds

Put $\lambda=J^{5/2}/n+(1+\log J)^2/\sqrt n$. Uniformly for $1\le J\le c n^{1/4}$ and $c\le1$,

$$
J^{3/2}\lambda\le c^4+O(n^{-1/8}(1+\log n)^2).
$$

Take $c$ small enough relative to the absolute constants and then $n$ sufficiently large. Absorption in (15) gives $Z_1\lesssim\sqrt J+\lambda Z_0$. Substituting in (16) introduces a further coefficient $O(J^{5/2}\lambda/n)$ of $Z_0$, bounded by $O((J/n)J^{3/2}\lambda)$. This is absorbed with the previous term and proves $Z_0\lesssim J^{3/2}/\sqrt n+J^3/n$. Formula (11) costs a further $O(J^{1/2})$, giving a Gram error at most $C(c^2+c^{7/2}n^{-1/8})$. Reducing $c$ if needed keeps this below half the comparison lower bound. As before, the lower orders can be included by choosing the final constant so that no new layer is required there.

## 6. Reproduction

I used Python 3.13.5. The [independent checker](sharp-identities.py) requires Python 3.10 or later with assertions enabled and uses only the standard library. From this folder run

```sh
python3 -B sharp-identities.py
```

The Legendre recurrence test passed for all 2,550 positive-index coefficients through $s=100$. It also checks the constant coefficient and both partial-sum identities. At $n=4J+1$ for $J=1,2,4,6,8,10$, it checks every eligible even $j$ in the corrected polynomial identity. It compares the projected mixed terms before and after the cancellations as linear forms in independent entries of $F$, using the trial $z=C_n+7/3$. The outputs report 4, 28, 224, 756, 1,792 and 3,500 mixed rows. These finite tests verify algebra, including the cutoff edges, separately from the proof of uniform estimates.

The original and corrected SHA-256 digests follow.

```text
6f52f75bdde974236cafe229a8a22c439c20fbf25237107980e20d8f63092c03  growing-sharp.md before correction
3cc82c149886b3e5522462fbfb4b5dce70bdab9fcbe669003249aefdd3dc9c00  growing-sharp.md reviewed version
ad2c8a4144fe0e0eaad0c5b59249a322688cb711ffe9bd82ea18238aa45d1b5c  growing.md
```
