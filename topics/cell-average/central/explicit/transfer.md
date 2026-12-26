# Quantitative transfer of Legendre solutions

For the [projection argument](projection.md) take $0\le x<1$ and $w=\sqrt{1-x^2}$. Write $p_l$ for any linear combination of $P_l$, the Legendre polynomial with $P_l(1)=1$, and the second solution $Z_l^{\mathrm{real}}$ with initial values $\mathrm{arctanh}(x),x\thinspace\mathrm{arctanh}(x)-1$. Hold both coefficients fixed when differentiating. Put $h_l=w^2 p_l'$, $q_l=lw p_l$ and $U_l=(h_l,q_l)^{\mathsf T}$.

## 1. Propagation

The recurrence gives

$$
U_{l-1}=
\begin{pmatrix}1&0\\
0&(l-1)/l\end{pmatrix}
\begin{pmatrix}x&-w\\
w&x\end{pmatrix}U_l.
\tag{1}
$$

The Euclidean norm cannot grow going backwards. To sharpen this, the step on $U_l/\sqrt l$ preserves the form

$$
D(l)=\begin{pmatrix}1-1/l&-x/(2lw)\\
-x/(2lw)&1\end{pmatrix}
$$

by matrix multiplication for $l>1$. Its eigenvalues are $1-(1\pm1/w)/(2l)$. The eigenvectors are fixed, so after division by the larger eigenvalue the forms increase in positive semidefinite order with $l$. Using the normalized form at $N$ first and at $k+1$ last, for $1\le k\le N$ with $kw\ge1$ we get

$$
|U_k|^2\le\frac k N
\frac{2kw+w+1}{2kw+w-1}|U_N|^2.
\tag{2}
$$

**Lemma 1.** If $|U_N|\le1$, for $1\le k\le N$ we have

$$
|U_k|\le\min(1,\sqrt{3(k+2/w)/N}),\qquad
|q_k|\le2.5\sqrt{k/N}.
\tag{3}
$$

**Proof.** For $kw\ge1$ use (2). Otherwise let $K=\min(N,\lceil1/w\rceil)$. Then $|U_K|\le\sqrt{3K/N}$, also when $K=N$. This proves the first bound by contraction. For $k<K$ iterate
$|q_{l-1}|/(l-1)\le |q_l|/l+w|h_l|/l$ up to $K$. Hence

$$
|q_k|\le\sqrt{3k/N}\sqrt{k/K}(1+Kw\log(K/k)).
$$

For $w\le1/3$ use $Kw\le4/3$ and $(1+(4/3)y)\exp(-y/2)<1.44$ for $y\ge0$. For $w>1/3$ we have $K\le3$. Contraction suffices when $K/k\le2$. For $k=1,K=3$ use $|q_1|\le|U_2|/2$. $\square$

**Lemma 2.** For $|U_N|\le1$ and $1\le b<(N-1)/2$,

$$
\left|\sum_{i=1}^b h_{2i+1}\right|\le\frac6w\sqrt{b/N}.
$$

Indeed $h_l=l(l+1)(p_{l-1}-p_{l+1})/(2l+1)$. In the telescoping sum, $p_2$ has coefficient $12/7$ and other interior coefficients have magnitude at most $1.02$ by subtraction. The last coefficient has magnitude at most $b+1$. Apply (3) and $\sum_{i=2}^b 1/\sqrt i\le2(\sqrt b-1)$.

## 2. The usual solutions

**Lemma 3.** For $k\ge1$ put $V_k=(P_k,wP_k'/k)$. Then $|V_k|\le1$. For $kw\ge1$,

$$
|V_k|\le\sqrt{\frac{2}{\pi kw}\frac{2kw+w+1}{2kw+w-1}}\le1.4/\sqrt{kw}.
\tag{4}
$$

For odd $k$,

$$
P_k(x)^2+\left(\frac2\pi Z_k^{\mathrm{real}}(x)\right)^2\le\frac2{\pi k w}.
\tag{5}
$$

**Proof.** In (1) the forward step on $U_k/k$ is a contraction. At $k=1$ we have $|V_k|=1$. Take any unit projection $p$ of the two solutions in (5), $x=\cos\theta$, and set $Y=\sqrt{\sin\theta}\thinspace p_k(\cos\theta)$. The Legendre equation gives $Y''+L Y=0$ with $L=(k+1/2)^2+1/(4\sin^2\theta)$. Thus $Y^2+(Y')^2/L$ increases up to $\pi/2$. There the two solutions have orthogonal initial data of lengths $2/(\pi l_j)$ for the value and $l_j$ for the derivative, with $k=2j+1$ and $l_j$ from [the Wallis estimates](../effective-even/horizontal.md). This follows from parity and the Wronskian. Both $4/(\pi^2 l_j^2)$ and $l_j^2/L(\pi/2)$ are at most $2/(\pi k)$ by (2) there. This proves (5). For the first solution at fixed $w>0$ the energy bound also gives $\limsup_{k\to\infty} k w |V_k|^2\le2/\pi$ along odd degrees. Applying (2) with those as terminal indices proves (4) since $|U_k|=kw |V_k|$. $\square$
