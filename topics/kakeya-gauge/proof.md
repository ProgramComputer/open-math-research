# Zero measure at the iterated logarithm for planar Besicovitch sets

**Theorem.** There is a compact Lebesgue-null set in the Euclidean plane containing a unit segment in every direction and having Hausdorff measure zero simultaneously for the gauges

$$
h(d)=d^2\log(1/d),\qquad
g(d)=d^2\log(1/d)\log\log(1/d)
$$

at small positive diameters $d$. In particular the answer to the question in [Chen, Yan and Zhong, p. 2](https://arxiv.org/pdf/2304.03633v2#page=2), left open in [Keich's study of planar Kakeya sets](https://doi.org/10.1112/S0024609398005372), is yes.

The idea is to give different portions of a unit segment their own blocks of slope digits. A block compresses the graphs on a short horizontal window. The window length enters the cost quadratically. We use that saving to pay for the second logarithm.

## One compact family

For a fixed sequence $0\le t_i\le2$, indexed from zero, form $F$ from all points

$$
\left(x,\sum_{i=0}^{\infty}\sigma_i 2^{-i-1}(x-t_i)\right),
\qquad 0\le x\le1,\qquad \sigma_i\in\lbrace -1,1\rbrace.
$$

The series converges uniformly on the compact product of the interval and sign space, so $F$ is compact. The slopes are every $m\in[-1,1]$ by expanding $(m+1)/2$ in binary, with the all-ones expansion allowed. In particular a single choice of signs supplies the whole graph for a given slope.

## Assigning the digits

For every positive integer $n$ split $[0,1]$ into $n$ equal groups. For group $r$ with $0\le r\lt n$, split $[r/n,(r+1)/n]$ into $M$ windows, where

$$
q=n^2+r,\qquad M=2^q.
$$

For window $0\le j\lt M$ let

$$
u=\frac r n+\frac{j}{nM},\qquad L=\frac1{nM},\qquad
D=3^{M+j},\qquad a=\frac L D.
$$

Assign the following block to $[u,u+L]$.

$$
t_{D+i}=u+ia\qquad(0\le i\lt 2D).
$$

The exponents $q$ are distinct across groups and stages since $n^2+n\le(n+1)^2$. The integers $M+j$ belong to $[2^q,2^{q+1})$ and are all distinct. Therefore the blocks $[D,3D)$ are disjoint. Take all unused entries to be zero. This defines one sequence independently of the desired accuracy. The entries lie between zero and $u+2L\le2$. Also $n\le M$ and $M^2\le3^M$ by elementary induction, hence $D\ge nM$ and $a\ge D^{-2}$.

## A cover using one block

Split the window into $D$ cells of width $a$. On the cell $[u+\ell a,u+(\ell+1)a]$, $0\le\ell\lt D$, keep the first $k=D+\ell$ signs and put $\rho=a2^{-k}$. The remaining terms satisfy

$$
|x-t_{k+i}|\le 16a(3/2)^i\qquad(i\ge0).
$$

Indeed, while $\ell+i\lt 2D$ the difference is at most $(i+1)a$. Afterwards $i\ge D$, so $a i^2\ge1$ and the difference is at most $3$. Both estimates follow using $i^2\le4(3/2)^i$, checked through $i=5$ and then by $(i+1)^2\le(3/2)i^2$ for $i\ge5$. Thus even signs in all later blocks contribute at most

$$
16a2^{-k-1}\sum_{i\ge0}(3/4)^i=32\rho
$$

in total absolute value to the tail starting at $k$.

There are $2^k$ prefix lines, each with slope of absolute value at most one. Divide the cell horizontally into $2^k$ intervals of width $\rho$. For each interval and each prefix, center a disk at the point of that prefix line over the left endpoint. The horizontal error is at most $\rho$ and the vertical error at most $33\rho$. The $4^k$ open disks of diameter $d=256\rho$ therefore suffice.

## Summing with unequal diameters

For $0\lt d\le1$ write

$$
W(d)=d^2(1+\log(1/d))(1+\log(1+\log(1/d))).
$$

This dominates $d^2$ and both gauges at small diameters. For $n\ge256$ every diameter is at most $256/n$. Since $a\ge D^{-2}$, $k\le 2D$ and $D\le 3^{2M}$,

$$
1+\log(1/d)\le 1+2D\log 2+2\log D\le5D,
\qquad
1+\log(1+\log(1/d))\le1+\log(5D)\le9M.
$$

Hence the cost per cell is at most $4^k W(d)\le C a^2 DM$ with $C=10^8$. Each window costs at most $C L^2 M=C/(n^2M)$. This is uniform in its position. The $M$ windows cost at most $C/n^2$ in a group, and the $n$ groups cost at most $C/n$. This proves vanishing at arbitrarily small scales for the same $F$.

## Every direction

Take $E=F\cup\lbrace (y,x):(x,y)\in F\rbrace$. A unit vector $(v,w)$ with $|v|\ge |w|$ has $v\ne0$ and $|w/v|\le1$. Use the corresponding graph in $F$, starting at $x=0$ for $v\gt 0$ and at $x=1$ for $v\lt 0$. The parameter $x$ stays in the interval for a full unit of travel. When $|v|\lt |w|$, interchange coordinates. This gives all oriented unit vectors. The union is compact, and adding the swapped cover doubles the cost at most. Each disk is contained in a square of area $d^2$, so the same covers give Lebesgue measure zero. For any scale and positive budget, $n$ can be taken large enough that every diameter is below that scale and $e^{-1}$, and both gauge sums are below budget. These finite covers witness both Hausdorff nullities. $\square$
