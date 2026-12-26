# The initial rank test always passes at even half degree

Proposed lemma for Section 2 of [the degree recurrence](layers.md). This excludes a common point of the two leading forms. The recursive positivity tests remain to be proved. The only computer calculation is the expansion of four fixed polynomials in one or two variables, independent of the half degree.

**Proposition.** Let $n=2m\ge4$ and $0<t\le1$. Every root $r$ of $q_n(r,1)$ satisfies $|r|\le1$, strictly if $t<1$. Every root $r$ of $(B_e)_{n+1}(r,1)$ has $|r|>1$ for $0\le e\le t/n$. Thus the leading forms are coprime and the rank test passes.

## 1. A coefficient estimate

Use $C_i=(2i+1)(i+1)=c_{2i}$, $M=C_m$, $\delta=z-M$, and $A_i=(4i+1)\binom{4i}{2i}/16^i$. The product endpoint kernel for $q$ is the one in the initial-data calculation of [the layer note](layers.md). More explicitly, in the even-even block it equals the sum of $u_i(a)u_j(b) F_i(a,x) F_j(b,y)$ over even $i,j$ with $i+j\le n$, multiplied by $ab$. Indeed $L$ annihilates all products of $q$ with that block and $q(1,1)=1$. Its value at $(1,1)$ and its leading coefficients therefore give, with $j=m-i$ in each displayed sum,

$$
1=\sum_{i=0}^m \frac{t(4i+1)z C_j}{(z-C_i)(z-C_{i-1})(z-tC_j)},\qquad
\frac{q_n(r,1)}{q_n(1,0)}=\sum_{i=0}^m d_i r^{2i},\qquad
d_i=\frac{A_i A_j\delta(z-t)}{A_m(z-C_i)(z-t C_j)}.
$$

Here $C_{-1}=0$ and $d_m=1$. Define for $i,j>0$ with $i+j=m$

$$
I_{ij}=\frac{(4i+1)M C_j}{(M-C_i)(M-C_{i-1})(M-C_j)},\qquad
S_{ij}=\frac{A_i A_j (M-1)}{A_m(M-C_i)(M-C_j)} .
$$

The trial polynomial $D_n(x)$ gives $\delta\ge t$. In the first identity the end terms $i=m$ and $i=0$ are at most $t/\delta$ and $t d_0/\delta$ respectively. For $i=m$ this follows from $(4m+1)z\le(z-C_{m-1})(z-t)$, since $M-C_{m-1}=4m+1$, $z-t\ge M\ge4m+1$ and $\delta\ge t$. For $i=0$ it uses $z-t\ge M$. Each other term is at most $I_{ij}$, by increasing $t$ to one and decreasing $z$ to $M$. The same operations on $t d_i/\delta$ give $t d_i/\delta\le S_{ij}$, since $t(z-t)/(z-t C_j)$ increases with $t$ and decreases with $z$. Consequently

$$
\delta(1-\textstyle\sum I_{ij})\le t(1+d_0),
\qquad
\sum_{i=1}^{m-1}d_i\le (\delta/t)\textstyle\sum S_{ij}.
$$

**Lemma.** One has $\sum (I_{ij}+S_{ij})<1$.

Use the Wallis bounds of `central/effective-even/horizontal.md`, equation (2), with index $2i$. They give $8(i+3/8)/\pi\le A_i^2\le8(i+2/5)/\pi$. Using $8/\pi<51/20$ bounds $S_{ij}^2$ from above by

$$
U=\frac{51(i+2/5)(j+2/5)}{20(m+3/8)}
\left(\frac{M-1}{(M-C_i)(M-C_j)}\right)^2 .
$$

The following majorant leaves a positive margin after summation. Put

$$
D=\frac1m\left(1+\frac{9}{8i(i+1)}+\frac{9}{8j(j+1)}-\frac{5}{4m}\right)-\frac{I_{ij}+I_{ji}}2 .
$$

Both $D$ and $D^2-U$ are strictly positive. This is a finite polynomial identity check. In each reduced fraction the numerator and denominator have nonnegative coefficients and positive constant after either substitution $(i,j)=(2+x,2+y)$ or $(i,j)=(1,1+y)$. Symmetry covers the remaining pairs. Run `python3 evenrank.py` with SymPy to check the expansions. Thus $S_{ij}<D$. Summing and using $\sum_{i=1}^{m-1}1/(i(i+1))=1-1/m$ gives $\sum(I_{ij}+S_{ij})<1-1/m^2$, proving the lemma.

## 2. Disk separation

The lemma gives $\sum_{i=1}^{m-1}d_i<1+d_0$. This would not suffice to compare the middle terms with a single endpoint. Instead set $f(u)=\sum d_i u^i$ and take $t<1$. The numbers $h_i=(z-C_i)/(z-t C_i)$ decrease with $i$. Thus $0<d_0=h_m/h_0<1$ and $d_i/d_{m-i}=h_{m-i}/h_i\ge d_0$. Every coefficient of $g(u)=f(u)-d_0 u^m f(1/u)$ is nonnegative. The leading coefficient is $1-d_0^2$, the constant is zero and the sum of the others is strictly below $(1-d_0)(1+d_0)$. Hence $g$ has no root on or outside the unit circle. On that circle $|u^m f(1/u)|=|f(u)|$, so $f$ cannot vanish there either. Rouché's theorem now gives $m$ roots of $f$ inside the circle, counted with multiplicity. Continuity of the maximizing eigenvalue and the coefficients yields the closed disk statement at $t=1$.

For $B_e$ let $L_i=2^{-i}\binom{2i}i$ and $\alpha=L_n/L_{n+1}=(n+1)/(2n+1)$, $\beta=L_{n-2}L_3/L_{n+1}$. In the top form of $B_e(r,1)$ multiplied by $z/L_{n+1}$, the constant is $z-tc_{n-1}$. The sum of the absolute values of its two other terms for $|r|\le1$ is at most

$$
(1-e)\alpha(z-c_{n-2})+e\beta(z-c_{n-4}).
$$

Since $\beta/\alpha=5n(n-1)/(2(2n-1)(2n-3))<1$, the difference $\beta(z-c_{n-4})-\alpha(z-c_{n-2})$ is largest at $z=M$, giving $(n+1)(n^2-n+3)/((2n-3)(2n+1))$. The difference between the constant and $\alpha(z-c_{n-2})$ is $n\delta/(2n+1)+(1-t)c_{n-1}\ge nt/(2n+1)$. The first loss times $e\le t/n$ is smaller since $n^2(2n-3)>(n+1)(n^2-n+3)$ at all $n\ge4$. This proves strict separation. There is no common point at $y=0$ since $q_n(1,0)>0$.

## 3. The effective bend

The restriction $e\le t/n$ is sufficient, and it can be replaced by the actual choice in equation (1) of `central/effective-even/horizontal.md`. Namely take

$$
K=\frac{(2n+1)(2n-1)}{n(n-1)},\quad
e=\frac{3\delta(z-t)(1+a)}{2(1-6b)(z-1)K(z-c_{n-2})}.
$$

In fact $M\ge15$ implies

$$
\frac{(z-t)(1+a)}{(1-6b)(z-1)}
\le \frac{z(z+1)}{(z-6)(z-1)}\le\frac{40}{21}.
$$

Since $K>4$ and $z-c_{n-2}=2n+1+\delta$, we have $e<(5/7)\delta/(2n+1+\delta)<1$. The extra loss estimated in Section 2 is at most $e(n+1)(n^2-n+3)/((2n-3)(2n+1))<en^2/(2n+1)< n\delta/(2n+1)$. Thus the same strict disk separation holds for the effective bend without any upper bound on the spectral value.

The effective bend itself need not satisfy $e\le t/n$. At $n=256,t=1$, the first sum in Section 1 at $z=M+11/2$ is greater than one, so $\delta>11/2$ by strict decrease. Consequently $ne>3n(11/2)/(2K(2n+1+11/2))>1$. The isolated calculation at the end of [evenrank.py](evenrank.py) checks these strict rational comparisons. It plays no role in the uniform proof.
