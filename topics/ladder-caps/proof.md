# All sufficiently large finite ladder edge caps fail

Let $P_{s,n}(t)$ count unordered vertex-disjoint packings of nonempty connected edge sets on the ordinary two-row, $n$-column ladder, with at most $s$ edges in each piece and weight $t$ per piece. Write $P_{\infty,n}$ when there is no cap. Different edge sets count separately.

**Theorem.** For every integer cap $s\ge266$ there is an integer $n$ with $2s/5\le n\le s/2$ for which $P_{s,n}$ has a nonreal zero.

## A transfer with one marked component

Union identifies the packings without a cap with edge subsets. The pieces are exactly the components containing an edge. A marked edge subset consists of such a subset and one distinguished component, which may be a single isolated vertex. Assign weight $u$ to each marked edge and $t$ to each other component containing an edge. Write $H_n(u,t)$ for the sum.

The unmarked frontier states are empty, one active, two active in separate components, and two in one component. Active means belonging to a component containing an edge. A component leaving the frontier is charged $t$ when active. In the state order given, the transfer, starting row and ending column are

$$
M(t)=\begin{pmatrix}
1&2&1&4\\
t&1+t&1&2+2t\\
t^2&2t&1&(1+t)^2\\
t&2&0&4+t
\end{pmatrix},\qquad
B=(1,0,0,1),\qquad V=(1,t,t^2,t)^{\mathsf T}.
$$

The counts in each transfer row come from the eight choices of the two new rails and new rung. At positive length $P_{\infty,n}=BM^{n-1}V$.

The columns containing marked vertices form one interval. Inside it use states $S_0,S_1,J,D$. In the first two, one vertex is marked and the other is respectively inactive or active. In $J$ both marked vertices are joined in the processed columns. In $D$ they are separate and must join in a future column. Every marked frontier component must touch the new frontier. Any two edges of different colors are vertex-disjoint. The middle transfer is

$$
T(u,t)=u\begin{pmatrix}
1&1&u&1\\
t&1&ut&t\\
2&0&3u+u^2&2\\
0&0&u^2&u
\end{pmatrix}.
$$

In a single-to-single transition the marked rail is required, and the unmarked rail is optional. In a single-to-double transition the marked rail is required and the rung gives the joined state. In a joined-to-joined transition there are three choices with two marked edges and one with three. In a separate-to-double transition both rails are required and the rung gives the joined state. A separate-to-single transition would drop one marked component.

Let $p,q$ be the numbers of columns before and after the marked interval. Write

$$
R=\begin{pmatrix}
2&2&u&1\\
2t&1+t&ut&t\\
2t^2&2t&ut^2&t^2\\
2t&2&ut&t
\end{pmatrix},\qquad
X=\begin{pmatrix}
1&1&0&2\\
t&1&0&t+1\\
1&0&0&1\\
0&0&0&0
\end{pmatrix}.
$$

The initial row for the marked interval is $A_0=(2,0,u,1)$ if $p=0$, and $A_p=BM^{p-1}R$ if $p>0$. Its final column is $W_0=(1,t,1,0)^{\mathsf T}$ when $q=0$, and $W_q=XM^{q-1}V$ if $q>0$. At entry a single marked vertex has two possible rows. The rail leading to it must be absent and the other rail is optional. If both vertices are marked then both rails are absent and the rung is optional. At exit from a single marked state, the unmarked rail and new rung are optional. Exit from a joined state allows only the rung, and exit from a separate state cannot complete the marked component. These choices give $R,X,A_0,W_0$ by the same closing rule as $M$.

For every $n\ge1$ the formula is

$$
H_n(u,t)=\sum_{p+q+\ell=n,\ \ell\ge1} A_p T^{\ell-1} W_q .
$$

For $n\le s/2$, at most one component is oversized, since two of them would have more than $3n-2$ edges. Thus at $t=-1$,

$$
P_{s,n}(-1)-P_{\infty,n}(-1)=\sum_{k>s}[u^k]H_n(u,-1).
$$

## The pole governing the weighted marked count

In this section set $t=-1$. Define the power series

$$
G(u)=\sum_{n\ge1}23^{-n}H_n(u,-1)
= \widetilde A(u)(23I-T)^{-1}\widetilde W,
$$

where $\widetilde A=A_0+B(23I-M)^{-1}R$ and $\widetilde W=W_0+X(23I-M)^{-1}V$. The series converges absolutely on $|u|\le9/8$ by the transfer bounds below. The matrix expression is its rational continuation. The characteristic polynomial of the marked transfer is

$$
f(u,v)=v^4-(u^3+4u^2+2u)v^3+(u^5+3u^4+6u^3+2u^2)v^2
-(2u^6+4u^5+4u^4)v+2u^7+2u^6 .
$$

For $|u|\le5/2$, eliminate $S_0,S_1,D$ from the right eigenvalue equation to see that $f(u,23)=0$ is equivalent to

$$
23=u^3+3u^2+\frac{2u^3(u+1)}{23-u^2}
-\frac{4u^5}{(23-u^2)(23^2-46u+2u^2)}.
$$

In fact multiplying the residual by the two denominators gives $f(u,23)$. The denominators are nonzero on that disk. For $u=(5/2)e^{i\theta}$, put $x=\cos\theta$. The squared modulus of $23-u^3-3u^2$ minus its value at $\theta=0$ is

$$
\frac{25}{16}(1-x)(1840x^2+2944x+1189).
$$

The quadratic has negative discriminant and positive leading coefficient, giving minimum modulus $91/8$. The other two terms have sum of absolute values less than seven, using $|23-u^2|\ge23-(5/2)^2$ and $|23^2-46u+2u^2|\ge23^2-46(5/2)-2(5/2)^2$. The cubic $u^3+3u^2-23$ has one real root in $(2,5/2)$ because its two local extrema are negative. Its complex conjugate pair has squared modulus $23$ divided by the real root and lies outside $|u|=5/2$. Rouché's theorem gives exactly one root of $f(u,23)$ counting multiplicity in $|u|<5/2$, and none on the circle. Rational sign evaluations locate this root $r$ in $(2.0166,2.0167)$.

The pole at $r$ is simple with positive coefficient. For the exact calculation let $v=23$, $w=v/r$, $Q=w^2-2w+2$ and $d=r^2/(w-r)$. The right and left eigenvectors of $T$ for $v$, with $J$ coordinate one, are

$$
e=\left((w-2)(r+d)/Q,-w(r+d)/Q,1,d\right)^{\mathsf T},
\qquad
l=\left(l_0,l_1,1,(l_0-l_1+2)/(w-r)\right)
$$

with $l_0=2(w-1)/Q$ and $l_1=2/Q$. Put $\Delta=v^4-5v^3+14v^2-16v+16$ and $z=v(v^3-5v^2+4v-4)/\Delta$. For any $u$ the two exterior factors of $G$ are

$$
\begin{aligned}
\widetilde A(u)&=(2z,4v(v^2-2v+2)/\Delta,uz,z),\\
\widetilde W&=\left(v(v^3-7v^2+8v-8)/\Delta,\ v^3(3-v)/\Delta,\ z,\ 0\right)^{\mathsf T}.
\end{aligned}
$$

Evaluate the eigenprojection $el/(le)$ between these factors at $u=r$. The root bracket and rational interval arithmetic give $f_v(r,23)>0$ and

$$
\frac1{20}
<
\frac{(\widetilde A(r)e)(l\widetilde W)}{(le) r(r-1) (-f_u(r,23)/f_v(r,23))}
<
\frac{53}{1000}.
$$

Here $-f_u/f_v$ is the derivative of the simple eigenvalue through $23$. Thus $G(u)=K/(1-u/r)+J(u)$ for a function $J$ holomorphic on a neighborhood of $|u|\le5/2$, with $K/(r-1)>1/20$.

On $|u|=5/2$ every entry of $23I-T$ has modulus at most $58$. Its determinant has modulus greater than $26000$, by the lower bounds on the two denominators and the residual. The row and column factors satisfy $\lVert \widetilde A\rVert_1<7$ and $\lVert \widetilde W\rVert_\infty<2$. Expanding the adjugate bounds each entry by $6\cdot58^3$, and the separated pole term has modulus at most $K/((5/2)/r-1)<1$. Together these estimates give $|J(u)|<10000$ on the circle. For $c>1$, Cauchy's coefficient bound on $|u|=c$ sums to a tail factor $c^{-s}/(c-1)$. It follows that

$$
\left|\sum_{k>s}[u^k]G(u)-\frac{K}{r-1}r^{-s}\right|
\le 10000(5/2)^{-s}.
$$

## Weighted transfer bounds

For a positive vector $q$, use $\max_i |w_i|/q_i$ as the column norm and $\sum_i |a_i|q_i$ as its dual row norm. The induced norm of a matrix is at most $L$ if its entrywise modulus sends $q$ to a vector coordinatewise at most $Lq$. In all of the bounds each entrywise modulus on $|u|=c$ is at most the entrywise modulus at $u=c$.

| Transfer | $c$ | $q$ | Norm bound |
|---|---:|---|---:|
| $M(-1)$ | | $(1000,276,386,770)$ | $51/10$ |
| $T(u,-1)$ | $9/8$ | $(358,358,1000,266)$ | $53/8$ |
| $T(u,-1)$ | $4$ | $(168,168,1000,625)$ | $119$ |
| $M(1)$ | | $(1,1,1,1)$ | $8$ |
| $T(u,1)$ | $5/4$ | $(337,337,1000,293)$ | $33/4$ |

Write $m,q$ for the weights on the unmarked and marked spaces. Let $L_M<L$ be the respective norm bounds and $\lVert R\rVert_{m\to q}=\max_i(\sum_j |R_{ij}|q_j)/m_i$, with the other mixed norm defined in the same way. Summing the geometric prefix and suffix bounds in the marked interval formula gives $|H_n(u,t)|\le C L^n$, where

$$
C=\frac1L\left(\lVert A_0\rVert_q+\frac{\lVert B\rVert_m\lVert R\rVert_{m\to q}}{L-L_M}\right)
\left(\lVert W_0\rVert_q+\frac{\lVert X\rVert_{q\to m}\lVert V\rVert_m}{L-L_M}\right).
$$

The two terms with denominators sum the positive prefix and suffix lengths. The minus-one cases give $C<36$ at $c=9/8$ and $C<.286$ at $c=4$. The plus-one case gives $C<200$.

For the weighted sum defining $G$, split off rows $n>s/2$ by the bound at $c=9/8$ and use the bound at $c=4$ for rows $n<2s/5$. In either case Cauchy's coefficient bound gives a contribution per row of at most $C(L/23)^n c^{-s}/(c-1)$. Summing the corresponding geometric progressions and multiplying by $r^s$ bounds the two omitted ranges by

$$
400(.963)^s \quad\text{and}\quad .119(.975)^s
$$

respectively. In the first case the prefactor is $C/((c-1)(1-L/23))$ and the rate is $(r/c)(L/23)^{1/2}$. In the second case the prefactor is $C(L/23)/((c-1)(L/23-1))$ and the rate is $(r/c)(L/23)^{2/5}$. The latter bound rounds the upper endpoint up by at most one. The first prefactor uses the exact rational value of $C$. The stated comparisons follow by squaring or taking fifth powers and using $r<2.0167$. The omitted rows can be split after coefficient extraction because the $9/8$ bound makes their row-weighted tail absolutely summable.

For $n\le s/2$ the marked correction equals the difference of the capped and free evaluations. Thus for every $s\ge266$,

$$
\begin{aligned}
r^s\left|
\sum_{2s/5\le n\le s/2}23^{-n}
(P_{s,n}(-1)-P_{\infty,n}(-1))
\right|
&> \frac1{20} - 10000(.807)^s-400(.963)^s-.119(.975)^s .
\end{aligned}
$$

## A real-rootedness upper bound from six moments

For any probability measure assigning equal mass to the zeros $-x_i$ of a real-rooted degree $n$ polynomial with nonnegative coefficients and constant term one, transform the roots to $y_i=(1+x_i)^{-1}\in(0,1)$. Then

$$
\frac{P(1+w)}{P(1)}=\prod_i(1+w y_i),\qquad
\frac{|P(-1)|}{P(1)}=\prod_i|1-2y_i|.
$$

For $0\le x<1$, let $I(x)$ be the cubic Hermite interpolant to $g(x)=\tfrac12\log(1-x)$ at nodes $1/5$ and $9/10$, with values and first derivatives interpolated. The interpolation remainder is nonpositive, because it is a negative fourth derivative times the product of two squared distances divided by $4!$. Thus $I(x)\ge g(x)$. Raising its coefficients separately, using the rational bounds for the two logarithms in the accompanying checker, gives the cubic majorant

$$
U(x)=.16-2.3x+5.814x^2-5.417x^3.
$$

Put $Q(y)=U(4y(1-y))=\sum_{k=0}^6 q_k y^k$. This majorizes $\log|1-2y|$, with the latter interpreted as $-\infty$ at $y=1/2$. Expanding the product at $w=0$ shows that

$$
\frac1n\log\left(\frac{|P(-1)|}{P(1)}\right)
\le q_0+\frac1n\sum_{k=1}^6 (-1)^{k+1} k q_k[w^k]\log P(1+w).
$$

A zero at $-1$ already gives the desired upper bound. The logarithm on the right uses the real value at $w=0$.

### A bound for the capped and free log difference

The [unrestricted ladder theorem](https://github.com/ProgramComputer/open-math-research/blob/73a7b351ff426dcaf02bca132067f1d5c61ce045/topics/covered-ladder/proof.md) gives only negative free zeros. Thus on $|w|\le1/10$,

$$
|P_{\infty,n}(1+w)|\ge P_{\infty,n}(1)(9/10)^n= (36/5)^n/4.
$$

Suppose $s\ge2n$. Any oversized component has more than $2n$ edges, hence more than $4n/3$ vertices, by the degree bound three. Every other nonempty component uses at least two vertices. Therefore the total number of nonempty components is at most $1+n/3$. The number of edge subsets with an oversized component is at most $(5/4)^{-s}H_n(5/4,1)$, by counting a marked oversized component. The $t=1$ weighted bound now gives

$$
\left|\frac{P_{s,n}(1+w)}{P_{\infty,n}(1+w)}-1\right|
\le
880\left(\frac{33/4}{8(5/4)^2}\frac{(11/10)^{1/3}}{9/10}\right)^n
<880(.76)^n.
$$

The right side is below $1/2$ for $n\ge107$. Taking the power-series branch of the log of a perturbation of one, its log difference has modulus at most $1760(.76)^n$ on the same disk.

### A bound for the free log and its limiting coefficients

The scalar resolvent $B(vI-M(1+w))^{-1}V$ has denominator and numerator

$$
\begin{aligned}
D(v,w)&=v^2(v-1)(v-8)-2wv^3-3wv^2+(8w+2w^2+w^3)v-2w^3,\\
N(v,w)&=(2+w)v^3+(-2+4w)v^2+(-6w-2w^2-w^3)v+2w^3.
\end{aligned}
$$

For $|w|\le1/10$, Rouché's theorem on $|v|=3$ and $|v-8|=2$ gives three denominator roots inside the first circle and one simple root $\lambda(w)$ inside the second. On $|v|=3$, the unperturbed modulus is at least $90$, the perturbation is at most $10.565$, and the numerator is at most $80.165$. On $|v-8|=2$, after division by $|v|^2$, the unperturbed modulus is at least $10$ and the perturbation is less than $3$. Coefficient extraction in the resolvent gives

$$
P_{\infty,n}(1+w)=\lambda(w)^n A(w)+E_n(w),\qquad
A(w)=\frac{N(\lambda(w),w)}{\lambda(w)D_v(\lambda(w),w)},\qquad
|E_n(w)|\le 2\cdot3^n .
$$

The residue at the simple root is the first term and the integral of $v^{n-1}N/D$ on $|v|=3$ is the error. The free absolute lower bound above forces $A$ to be nonzero on $|w|\le1/10$, since if $A(w)=0$ there, $|P_{\infty,n}(1+w)|$ would have the smaller exponential rate at that $w$ for all $n$. We have $A(0)=1/4$, $\lambda(0)=8$. In the logarithm there is therefore an error of modulus at most $16(5/12)^n$ for $n\ge107$, by applying the logarithm perturbation bound to $-E_n/P_{\infty,n}$.

For an analytic function $S(w)$, put $\mathcal L(S)=\sum_{k=1}^6(-1)^{k+1} k q_k[w^k]S$. Cauchy's estimate on $|w|=1/10$ gives $|\mathcal L(S)|\le L_0\sup |S|$ with $L_0=\sum_{k=1}^6 k|q_k|10^k$. All coefficients of the logarithmic derivatives needed through degree five come from rational truncated series. Solve $D(\lambda(w),w)=0$ with constant $8$ by formal Newton iteration, form $A(w)$, and use $(\log f)'=f'/f$. With $u_0=q_0+\mathcal L(\log\lambda)$ and $u_1=\mathcal L(\log A)$, the checker obtains $u_0<-0.818$ and $0<u_1<4$. It evaluates their exact rational values in the inequality

$$
u_0+\frac{u_1}{107}
+\frac{L_0}{107}\left(1760(.76)^{107}+16(5/12)^{107}\right)
<\log(9/20).
$$

A rational lower bound for $\log(9/20)$ suffices. Each positive error term decreases with $n$. Since $P_{s,n}(1)\le8^n/4$, the real-rootedness moment bound now gives

$$
|P_{s,n}(-1)|\le\frac14 (18/5)^n
\qquad(n\ge107,\ s\ge2n)
$$

whenever this capped polynomial is real-rooted.

## Contradiction in the length window

The free polynomial satisfies the same upper bound at $-1$ for $n\ge107$. Indeed its scalar resolvent at $t=-1$ is

$$
\frac{2v}{3(v^2-v+2)}-\frac{2(v+12)}{3(v^2-4v+8)}.
$$

The four poles have modulus at most $\sqrt8<3$ and residues of absolute value less than $1,1,3,3$. This gives $|P_{\infty,n}(-1)|\le8\cdot3^{n-1}\le(18/5)^n/4$ for $n\ge107$.

When $s\ge266$, all lengths in the window satisfy $n\ge107$ and $s\ge2n$. If every capped polynomial in the window were real-rooted, the absolute weighted sum of the capped and free difference, multiplied by $r^s$, would be at most

$$
\frac{1}{2(1-(18/5)/23)}\left(r((18/5)/23)^{2/5}\right)^s
< .593(.961)^s .
$$

The lower bound from the marked pole contradicts this, since

$$
10000(.807)^{266}+400(.963)^{266}+.119(.975)^{266}+.593(.961)^{266}<1/20
$$

and every summand decreases for $s\ge266$. Hence a capped row in the window has a nonreal zero.

The audit files independently enumerate the marked transfer on small boards and check the stated determinant identities, residues, weighted norms, logarithm rounding, moment coefficients and closing inequality using rational arithmetic. [Classification issue](https://github.com/ProgramComputer/open-math-research/issues/450)
