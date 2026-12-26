# Positive cubature for a degree-independent range of anisotropies

Reviewed partial theorem for [Cui, Ding and Wu, Conjecture 3.2](https://arxiv.org/pdf/2212.05045v1#page=20) and [issue 726](https://github.com/ProgramComputer/open-math-research/issues/726), 26 December 2026 UTC. No formal verification or priority claim.

**Theorem.** For every total degree $k\ge2$ and $3/5\le|\theta|\le1$, a single square attains the infimum over all nonnegative polynomials. More precisely the optimal residual has a positive cubature rule with at most $n(n+2)$ points, where $n=\lfloor k/2\rfloor$. The construction proves Conjecture 3.1 in this range as well. The endpoints were already proved in Theorems 5.1 and 5.2. The estimate below is uniform in $n$.

## Roadmap

Swap coordinates if necessary. Write $I$ for uniform probability integration on $[-1,1]$, $E$ for the mean of the two endpoint values and $C=I\otimes I$, $X=E\otimes I$, $Y=I\otimes E$. Divide the boundary form by $1+|\theta|$, so it becomes $X+tY$ with $t=(1-|\theta|)/(1+|\theta|)\le1/4$. It suffices to handle $0<t\le1/4$.

We find a polynomial $q$ of total degree $n$ and a number $\lambda$ so that the residual $L=\lambda C-X-tY$ kills every multiple $qr$ of degree at most $2n$. Thus we can divide by $q$ in $x$ and need only integrate remainders of $x$-degree below $n$. Use Lobatto nodes for $y$. At each of those ordinates take the $n$ roots of $q$ in $x$. The point is to prove that all roots are interior and every interpolatory weight is positive even at the two extreme ordinates. Simple roots alone do not guarantee the weight signs.

## 1. The polynomial

Write $P_i$ for the usual Legendre polynomial, $P_i(1)=1$. Put $c_i=(i+1)(i+2)/2$ and

$$
D_i=P_{i+1}^{\prime}=\sum_{0\le l\le i,\ l\equiv i\bmod 2}(2l+1)P_l,\qquad D_i(1)=c_i.
$$

These identities follow by orthogonality and integration by parts. In fact $I(P_{i+1}^{\prime}P_l)$ is one for the indicated indices and zero for the opposite parity. See the [orthogonality table](https://dlmf.nist.gov/18.3.T1), [root theorem](https://dlmf.nist.gov/18.2.vi), [recurrence table](https://dlmf.nist.gov/18.9.T1), [derivative identity](https://dlmf.nist.gov/18.9.E17) and [uniform bound](https://dlmf.nist.gov/18.14.E1) in the NIST Digital Library of Mathematical Functions. Use both Jacobi parameters zero.

Restrict the symmetric eigenproblem for the boundary form, relative to $C$, to the block spanned by $P_i(x)P_j(y)$ with $i+j\le n$, $i\equiv n\bmod 2$, $j$ even. Take its top eigenvalue $\lambda$. The trial function $D_n(x)$ gives $\lambda\ge c_n+t$. The endpoint sum of squares in each variable separately gives $\lambda\le(1+t)c_n$ by Cauchy–Schwarz. Indeed in one parity block the sum of squares at 1 of the orthonormal basis elements through degree $l$ is $c_l$, taking $l$ of the prescribed parity.

Take an eigenvector with positive coefficients in this product basis. The matrix in the orthonormal basis is entrywise nonnegative, with positive entries between any two indices sharing a row or column. This connects all indices via the smallest pair, so the top eigenvector may be chosen strictly positive. The other parity blocks are orthogonal for both forms. Consequently $L(qr)=0$ for every polynomial $r$ of degree at most $n$, without a parity restriction.

Write $q_{ij}$ for the $P_i(x)P_j(y)$ coefficient in $q$. Testing on each basis vector gives $\lambda q_{ij}=(2i+1)R_j+t(2j+1)T_i$, with the two trace coefficients defined as follows. If $R_j$ is the $P_j(y)$ coefficient in $q(1,y)$ and $T_i$ the $P_i(x)$ coefficient in $q(x,1)$, put $a_j=R_j/\lambda$, $b_i=tT_i/\lambda$, and scale so that $a_0=1$. Then

$$
q(x,y)=\sum_j a_j P_j(y)D_{n-j}(x)+\sum_i b_i P_i(x)D_{n-i}(y).
$$

For example, at $n=1$ we have $\lambda=3+t$, $b_1=t$, and $q=(3+t)x$.

All sums retain the indicated parities. Evaluate at each boundary to get

$$
a_j=\frac{2j+1}{\lambda-c_{n-j}}\sum_{i\le n-j}b_i,\qquad
b_i=\frac{t(2i+1)}{\lambda-tc_{n-i}}\sum_{j\le n-i}a_j.
$$

## 2. Controlling the lower Legendre derivatives

Set $A=\sum a_j$, $\rho=t/(1-t)\le1/3$. For $j>0$ the preceding equations give

$$
a_j\le \rho A\frac{(2j+1)c_{n-j}}{(c_n-c_{n-j})c_n}.
$$

Indeed the sum of $2i+1$ over the allowed $i\le n-j$ is $c_{n-j}$. To sum this bound, write $m=\lfloor n/2\rfloor$ and $H=\lfloor n^2/4\rfloor$. For $j=2,4,\ldots,2m$,

$$
\frac{(2j+1)c_{n-j}}{c_n-c_{n-j}}
= (n-j+1)\left(1+\frac1{2j}\right)\left(1-\frac{j-1}{2n-j+3}\right)
\le(n-j+1)\left(1+\frac1{2j}-\frac{j-1}{2n+1}\right).
$$

Here $\sum(n-j+1)=H$. The sum $\sum(n-j+1)(j-1)$ equals $m(2m^2+1)/3$ for $n=2m$ and $m(m+1)(2m+1)/3$ for $n=2m+1$, hence is at least $nH/3$. The terms with $1/(2j)$ sum to at most $n/4+H/8$ by separating $j=2$. Since $n/(6n+3)\ge1/8$ for $n\ge2$, the whole sum is at most $H+n/4<c_n/2$. It is empty at $n=1$. Thus

$$
A-1<\rho A/2,\qquad A<6/5 .
$$

Fix $y\in[-1,1]$ and write $q_y(x)=q(x,y)=D_n(x)+\sum_i e_i D_i(x)$, allowing a correction at $i=n$. In the second sum of the expansion in Section 1 put $h_i=b_i/(2i+1)$. These numbers are nonincreasing in steps of two. Substituting $(2i+1)P_i=D_i-D_{i-2}$, where negative indices denote zero, the coefficient at $D_i$ from this sum is

$$
h_i D_{n-i}(y)-h_{i+2}D_{n-i-2}(y).
$$

Here $h_i=0$ beyond the index range. Its absolute value is at most its value at $y=1$, since its Legendre coefficients in $y$ are nonnegative and $|P_l|\le1$. These bounds sum by cancellation to $h_p c_{n-p}$ for $p=n\bmod 2$. Thus

$$
\sum_i|e_i|\le A-1+h_p c_{n-p}\le A-1+\rho A
< 3/5.
$$

For the weight test write $d_i=e_i+\mathbf1_{i=n}$. Set $\tau=1/\lambda$ unless $y=\pm1$, where $\tau=1/(\lambda-t c_n)$. We claim

$$
\left|\sum_i d_i(1-\tau c_i)\right|<2/5. \tag{1}
$$

Indeed, $\sum_i d_i=\sum_j a_jP_j(y)+h_pD_{n-p}(y)$ and $\sum_i d_i c_i=q(1,y)=\lambda\sum_j a_j P_j(y)$. For $|y|<1$ the difference is $h_pD_{n-p}(y)$ with magnitude at most $\rho A$. At an endpoint the expression inside the absolute value is

$$
h_p c_{n-p}-\frac{Atc_n}{\lambda-tc_n}.
$$

The two terms being subtracted both belong to $[0,\rho A]$ and $\rho A<2/5$.

## 3. Roots and weights

Put $N=n+1$. For fixed $z\in(-1,1)$ consider any solution of the Legendre recurrence

$$
(j+1)F_{j+1}=(2j+1)zF_j-jF_{j-1},\qquad j\ge1.
$$

Define $B_j(F)=j(F_{j-1}-z F_j)$ and $M_j(F)^2=B_j(F)^2+j^2(1-z^2)F_j^2$ for $j\ge1$. Then

$$
M_{j+1}(F)^2=B_j(F)^2+(j+1)^2(1-z^2)F_j^2 .
$$

This follows by writing the left side as $(j+1)^2[(F_{j+1}-zF_j)^2+(1-z^2)F_j^2]$. In particular $M_j$ is nondecreasing. For $F_j=P_j(z)$ the derivative identity gives $B_j(P)=(1-z^2)P_j^{\prime}(z)$.

At every zero $z$ of $P_N$, we have $M_N(P)=|B_N(P)|>0$. Thus $|D_i(z)|\le|D_n(z)|$ for all $0\le i\le n$. Section 2 shows $q_y$ has the sign of $P_N^{\prime}$ there. Hence $q_y$ has one simple root between each pair of consecutive zeros of $P_N$. At each such root $z$, the sign of $q_y^{\prime}(z)$ is opposite to that of $P_N(z)$.

We claim the cardinal polynomial at every such $z$ has strictly positive integral under $I-\tau E$. For this, let

$$
S_j=I_x\frac{P_j(x)-P_j(z)}{x-z}.
$$

This sequence starts with $0,1$ and satisfies the same recurrence because $I(P_j)=0$ for $j\ge1$. Thus $j(P_{j-1}(z) S_j-P_j(z) S_{j-1})=1$ by induction. For $F_j=S_j-P_j(z)S_N/P_N(z)$,

$$
F_N=0,\qquad B_N(F)=-1/P_N(z),\qquad
|B_j(F)|\le |B_N(F)|\quad(1\le j\le N).
$$

For $j=i+1$ the derivative identity gives

$$
(1-z^2)I_x\frac{D_i(x)-D_i(z)}{x-z}
= B_j(S)+\chi,\qquad
\chi=z\ \text{for even }n,\quad \chi=1\ \text{for odd }n.
$$

Indeed, replace $1-z^2$ by $1-x^2+(x-z)(x+z)$ in the term with $D_i(x)$. Taking the divided difference of $(1-x^2)D_i(x)=j(P_{j-1}(x)-xP_j(x))$ gives $B_j(S)$ after integration. The remaining term $I[(x+z)P_j^{\prime}(x)]$ equals $\chi$ by integration by parts and parity. The analogous endpoint mean on the left is $\chi c_i-zD_i(z)$ by direct substitution.

Sum with coefficients $d_i$. The terms with $D_i(z)$ sum to zero since $q_y(z)=0$. This also allows $S$ to be replaced by $F$ in the sum of $B$ terms. Hence

$$
(1-z^2)(I_x-\tau E_x)\frac{q_y(x)}{x-z}
=B_N(F)+\sum_i e_i B_{i+1}(F)+\chi\sum_i d_i(1-\tau c_i).
$$

The first term has the sign of $q_y^{\prime}(z)$ and magnitude at least one. The absolute values of the last two terms by Section 2 add to a number strictly below $(3/5)|B_N(F)|+2/5\le |B_N(F)|$. Division by $(1-z^2)q_y^{\prime}(z)$ proves the weight claim. Interpolation therefore represents $I-\tau E$ on degree at most $n-1$ by positive weights at these roots.

## 4. Combining the rules

For any polynomial $p$ of total degree at most $2n$, divide in $x$ to get $p=qr+s$, where $\deg r\le n$, $\deg s\le2n$, and $\deg_x s<n$. Indeed the coefficient of $x^n$ in $q$ is a nonzero constant, so each division step respects total degree. Thus $L(p)=L(s)$.

Apply the $(n+2)$-node Gauss–Lobatto formula for $I_y$, exact through degree $2n+1$. Each endpoint has weight $1/((n+1)(n+2))=1/(2c_n)$.
Here is a direct justification of that rule. Interpolate at the endpoints and the $n$ distinct roots of $D_n$. The nodal polynomial $(1-y^2)D_n(y)$ integrates to zero against every polynomial of degree at most $n-1$, by integration by parts and orthogonality of $P_{n+1}$. Division by the nodal polynomial proves the claimed exactness. Testing on $(1\pm y)D_n^2$ gives the endpoint weights, since $I(D_n^2)=c_n$ by the Legendre expansion. At each interior node $z$, test $(1-y^2)(D_n(y)/(y-z))^2$ to obtain strict positivity.

For a node $y$ of weight $w_y$, let $l_y=\lambda$ at interior nodes and $l_y=\lambda-t c_n$ at the two endpoints. Then

$$
L(s)=\sum_y w_y l_y (I_x-l_y^{-1}E_x)s(x,y).
$$

Since $l_y>0$ and $\tau=l_y^{-1}$, Section 3 represents each term with strictly positive weights. Every evaluation is at a zero of $q$, so it gives the same value for $s$ as for $p$. The nodes and weights are invariant under each coordinate reflection by parity and uniqueness of the interpolation weights. The same formula therefore holds through degree $2n+1$, since averaging a polynomial over those reflections lowers odd total degree.

For nonnegative $p$, this proves $L(p)\ge0$. Equality holds on $q^2$, whose integral is positive. Upon division by $\lambda$, evaluating at the constant one gives the required total weight. Group equal reflected orbits, counting a point on an axis only with its actual multiplicity. The [source, Definition 3.8 and (3.19)](https://arxiv.org/pdf/2212.05045v1#page=12) allows the closed square, so the extreme ordinates are permitted. The positive cubature consequently gives the sharp boundary weight $1/((1+|\theta|)\lambda)$ in the authors' convention. Boundary zeros of the denominator do not improve the infimum, since the ratio is then infinite. The case $t=0$ uses $q=D_n$ directly. At the endpoints we use the convention of Theorems 5.1 and 5.2 permitting the missing direction to have zero weight.
