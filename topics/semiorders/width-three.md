# Real-rooted descent polynomials of width-three semiorders

Let $G$ be the incomparability graph of a naturally labelled semiorder in interval order, with clique number at most three. Let $F(G)$ be its clique-partition polynomial with singleton weight 1 and block weight $t A_{s-1}(t)$ for $s \ge 2$. Split each extension before each left-to-right maximum. Every following label in the same block is smaller than the maximum and incomparable to it, hence the block is a clique by the interval property. Conversely, order the blocks by increasing maximum, put the maximum first and order each tail freely. If a later label had to precede an earlier label in another block, it would also have to precede its own block maximum, a contradiction. There are no descents between blocks. Each nonsingleton block contributes one initial descent plus the descents of its tail, giving exactly these weights with $A_j$ the ordinary Eulerian polynomial on $j$ letters. For distinct endpoints $a,b$ put

$$
\Delta_G=F(G-a)F(G-b)-F(G)F(G-a-b).
$$

We show that $\Delta_G(t)>0$ for every connected $G$ with at least two vertices and every $t<0$. It follows that every width-three semiorder descent polynomial is real-rooted. For a connected graph, it strictly interlaces each endpoint deletion, with the largest root moving right under insertion whenever the smaller polynomial has a root.

## Articulation and reduction to a path square

Suppose $G=A\cup B$ with $A\cap B=\{v\}$ and $v$ separates $a$ from $b$. The block containing $v$ lies in one side. If $v$ is a singleton, the first two terms below count its contribution twice.

$$
F(G)=F(A)F(B-v)+F(A-v)F(B)-F(A-v)F(B-v).
$$

Apply the formula to the four polynomials formed by retaining or deleting each endpoint, giving the matrix factorization

$$
\begin{pmatrix}F(G)&F(G-b)\\F(G-a)&F(G-a-b)\end{pmatrix}
=
\begin{pmatrix}F(A)&F(A-v)\\F(A-a)&F(A-a-v)\end{pmatrix}
\begin{pmatrix}0&1\\1&-1\end{pmatrix}
\begin{pmatrix}F(B)&F(B-b)\\F(B-v)&F(B-v-b)\end{pmatrix}.
$$

Taking determinants gives $\Delta_G=\Delta_A\Delta_B$, with terminal choices $a,v$ and $v,b$ respectively.

In interval order, an edge from vertex $i$ to vertex $j$ forces the whole interval of labels $[i,j]$ to be a clique. The width bound permits only distance-one and distance-two edges. Each distance-one edge within a connected component is present. An absent distance-two edge makes the intervening vertex an articulation. Cutting there successively leaves squares of paths, including the two-vertex path.

## Path-square transfer

For the square of a path on $n$ vertices write $F_n$, with $F_0=F_1=1$, $F_2=1+t$, and $F_3=1+4t+t^2$. For $n\ge4$,

$$
F_n=F_{n-1}+tF_{n-2}+(2t+t^2)F_{n-3}+t^2F_{n-4}.
$$

The final vertex can be a singleton, paired with its immediate predecessor, paired with the vertex two back, or in the final three-vertex clique. Pairing two back leaves the immediate predecessor either a singleton or paired with the vertex three back. The endpoint difference is $\Delta_n=F_{n-1}^2-F_nF_{n-2}$.

Set $u=-t>0$, $c=2-2/u$, $A=u-2+3/u$, and

$$
Q=1-z+c z^2-Az^3-cz^4-z^5-z^6.
$$

The generating function is

$$
\sum_{n\ge2}\Delta_n(z/u)^n
=\frac z u\left(\frac{1+z^2}{Q}-1\right).
$$

To see this, define the state $V_n=(F_n,F_{n-1},F_{n-2},F_{n-3})^\mathsf{T}$ for $n\ge1$ with $F_{-1}=F_{-2}=0$. The recurrence gives $V_n=T V_{n-1}$ for $n\ge2$, including the direct checks for $F_2$ and $F_3$, where $T$ has rows

$$
(1,-u,u^2-2u,u^2),\quad (1,0,0,0),\quad (0,1,0,0),\quad (0,0,1,0).
$$

The first coordinate of $V_{n-1}\wedge V_n$ is $\Delta_n$. These wedges advance by the second exterior power of $T$. Its characteristic polynomial has descending coefficients

$$
1,\quad -u,\quad 2u(u-1),\quad -u^2(u^2-2u+3),\quad -2u^3(u-1),\quad -u^5,\quad -u^6.
$$

Cayley–Hamilton gives the order-six recurrence for $\Delta_n$ at $n\ge8$. Multiplying the ordinary generating function by its recurrence denominator gives the numerator coefficients at degrees 2 through 7

$$
u,\quad 2u-u^2,\quad u^2(u^2-2u+3),\quad 2u^3(u-1),\quad u^5,\quad u^6.
$$

Scaling the series variable by $1/u$ gives the displayed generating function. The exact identities can be checked by running the following command from this directory.

    uv run --offline --with sympy==1.14.0 python verify-width-three.py

## Strict positivity

For $0<u\le1$, write $b=-c\ge0$. After the constant term, the coefficients of $Q/(1-z)$ are $0,-b,-b-A,-A,-A-1,-A-2,\ldots$. Its reciprocal has nonnegative coefficients and constant 1. Multiplying that reciprocal by $1/(1-z)$ makes every coefficient of $1/Q$ positive. This proves $\Delta_n>0$.

For $1\le u\le2$, we have $0\le c\le1$. Set $R=1+z+(1-c)z^2$. The constant coefficient of $QR$ is 1 and all other coefficients are nonpositive. Degrees 1 and 2 vanish. Degree 3 equals $2c-1-A=5-u-7/u<0$ and degree 4 equals $-A-c^2$. The remaining signs follow by multiplication. The numerator $(1+z^2)R$ has nonnegative coefficients and its coefficients at degrees 0, 1, 2 are positive. Expand $1/(QR)$ as a geometric series in $1-QR$. Powers of the strictly positive degree-3 term, combined with the first three numerator coefficients, give strict positivity in all degrees.

For $u\ge2$, we have $1\le c<2$. Set $d=c-1$, $M=A-2c+1$, and define

$$
q=\max\left(0,\frac{2c^2-2c-2}{A},\frac{Acd-2c-2}{A-c^2}\right),
\quad k=\max(d,Ad+cq-c-1),
\qquad R=1+z-dz^2+qz^3+kz^4.
$$

The denominators are positive. With $x=u-2\ge0$, the numerator of $A-c^2$ is $x^3-x+2>0$, and $A>0$ is immediate. We have $q<M$ and $q<2$. For $q<M$, the numerator of $M$ is $x^2-x+1>0$. The numerators of $AM-(2c^2-2c-2)$ and $(A-c^2)M-(Acd-2c-2)$ are respectively

$$
x^4+x^3+3x+11,\quad x^5-3x^4+25x^2+47x+34.
$$

The latter is positive for $x\ge3$, and for $0\le x\le3$ use $x^2(3-x)\le4$. For $q<2$, the numerators of $2A-(2c^2-2c-2)$ and $2(A-c^2)-(Acd-2c-2)$ are respectively $2x^3+6x^2+18x+20$ and $4x^3+20x^2+50x+40$. Each denominator is a positive power of $u$.

The coefficients of $QR$ at degrees $3,\ldots,10$ are

$$
q-M,\quad k-q-A-c^2,\quad Ad+cq-c-k-1,\quad
-Aq+c^2+ck-c-2,\quad -Ak-cq+c-2,\quad
-ck+c-q-1,\quad -k-q,\quad-k.
$$

Degree 3 is strictly negative. Degree 4 is nonpositive for $k=d$. For $k=Ad+cq-c-1$, the bounds $q<2$ and $d<1$ give $k-q-A-c^2<2-c-1-c^2\le0$. Degree 5 is nonpositive by the definition of $k$. For degree 6, the two alternatives for $k$ give the two lower bounds on $q$ in its definition. The remaining degrees are nonpositive by $k\ge d$, $q\ge0$, and $1\le c<2$. Degrees 1 and 2 vanish and the constant term is 1. The numerator $(1+z^2)R$ has nonnegative coefficients because $0\le d<1$ and $k\ge d$. Its coefficients at degrees 0, 1, 2 are positive. The geometric-series argument applies again.

## Interlacing

The degree of $F(G)$ is the number of vertices minus the minimum number of cliques in a partition. Endpoint deletion drops the degree by zero or one. Both endpoint deletions of a connected graph remain connected when nonempty.

Induct on size. Choose an endpoint $a$ to delete, write $b$ for the other, and let $f=F(G-a)$ and $h=F(G-a-b)$. At every root $r$ of $f$,

$$
-F(G)(r)h(r)=\Delta_G(r)>0.
$$

By induction the signs of $h$ alternate at the roots of $f$ and its sign at the largest root of $f$ is positive. Thus $F(G)$ has a root between each consecutive pair of roots of $f$. It has another between the largest root of $f$ and zero since $F(G)(0)=1$. If the degree increased by one, the sign of its leading term at negative infinity gives one more root to the left of all roots of $f$. If $f$ is constant, $F(G)$ has degree at most one and the result is immediate. This accounts for the degree with distinct negative roots. For disconnected graphs the clique-partition polynomial is a product over components.

## Interpolation after one comparability deletion

Suppose both incomparability graphs have width at most three and the second adds one edge, in the same interval order. Give a clique partition weight $\lambda$ when it contains the new edge in a block, and keep its prior weight otherwise. Its polynomial is the desired convex combination.

If the new edge has label distance one, it joins two components $A,B$ by a bridge between their endpoints $a,b$. Indeed a missing consecutive edge separates all earlier vertices from all later vertices by the interval order property. Components outside these two contribute a real-rooted product. In the two joined components the weighted polynomial is

$$
F(A)F(B)+\lambda tF(A-a)F(B-b).
$$

For each side, the ratio $R_A=F(A-a)/F(A)$ or $R_B=F(B-b)/F(B)$ has a nonnegative constant part and positive residues at its poles, which are all real and negative. This follows from strict endpoint interlacing, including the placement of the largest root. A ratio for a singleton is the constant 1. At a complex number $t$ in the upper half-plane, $tR_A(t)$ has positive imaginary part, since each fraction $t/(t-r)=1+r/(t-r)$ for $r<0$ does, and $t$ itself does as well. Also $R_B$ has nonpositive imaginary part and is nonzero there, so $-1/(\lambda R_B)$ has nonpositive imaginary part for $\lambda>0$. The polynomial cannot vanish in the upper half-plane, and the coefficients are real. At $\lambda=0$ it is a product of the two real-rooted polynomials.

If the new edge has label distance two, write it $ab$, with $v$ between $a$ and $b$. Both edges $av,vb$ are already present by the interval order property. Outside the affected component the polynomial is a real-rooted product. Within it, any absent ordinary distance-two edge that remains absent is an articulation, and the endpoint determinant factors across that articulation as before. Thus for strict endpoint determinants it suffices to handle a square of a path with one weighted distance-two edge. The ordinary square runs to the left and right of $v$, each including $v$, have lengths $m,n\ge2$. Before adding $ab$ they share just $v$. The only new blocks are $\{a,b\}$ and $\{a,v,b\}$.

For a square run $A$ of length $m$ with endpoint $v$ and neighbor $a$, its terminal row entries are $(F(A),F(A-v),F(A-a),F(A-a-v))$. The other row is obtained by removing the endpoint away from $v$. When this is $a$ itself, use zero in the last two columns of that row since the new edge can no longer contribute. Thus for $m\ge2$ the rows of $E_m$ are

$$
(F_m,F_{m-1},F_{m-2}+tF_{m-3},F_{m-2}),\qquad
(F_{m-1},F_{m-2},F_{m-3}+tF_{m-4},F_{m-3}).
$$

The matrix of weighted polynomial values with endpoints present or deleted is $E_m \mathrm{diag}(M_0,\lambda M_1)E_n^\mathsf{T}$, where

$$
M_0=\begin{pmatrix}0&1\\1&-1\end{pmatrix},
\qquad
M_1=\begin{pmatrix}0&t\\t&t^2\end{pmatrix}.
$$

The first block is the articulation formula. The second follows by choosing $\{a,b\}$ or $\{a,v,b\}$ as the new block. Write the negative determinant of this product as $A_0+B_0\lambda+C_0\lambda^2$. At $\lambda=0$ and $\lambda=1$ it is strictly positive by the ordinary width-three theorem. The middle Bernstein coefficient is $(2A_0+B_0)/2$. The following exact certificate shows $2A_0+B_0\ge0$ for every pair of lengths and every $t<0$. The Bernstein expansion then gives strict positivity of the weighted determinant, including both endpoints.

Each $2$-column minor sequence of $E_m$, indexed by $m\ge2$, is a fixed linear combination of entries of the same exterior-square transfer used above. Its generating function in the scaled variable $z/u$ has denominator $Q(z)$. In column-pair order $(01,02,03,12,13,23)$ starting at 0, the numerators for $\sum_{m\ge2} \det(E_m[:,i,j])(z/u)^{m-2}$ are the following six polynomials:

$$
\begin{aligned}
P_{01}(z)&=-u+(u-2)z-(u^2-2u+3)z^2+(2-2u)z^3-uz^4-uz^5,\\
P_{02}(z)&=-1-z+(2-2u)z^2-uz^3-uz^4,\\
P_{03}(z)&=-1+(u-2)z,\\
P_{12}(z)&=-1+z+(1-u)z^2,\\
P_{13}(z)&=-1-z^2,\\
P_{23}(z)&=-z-z^3.
\end{aligned}
$$

By Cauchy–Binet, the bivariate generating function for $2A_0+B_0$, with indices $m-2,n-2$ in the scaled variables, is $H(z,w)/(Q(z)Q(w))$, where $H$ is computed from the minors of $\mathrm{diag}(M_0,M_1)$ by retaining only column pairs with one column in each block for the coefficient of $\lambda$:

$$
H(z,w)=2P_{01}(z)P_{01}(w)
-\sum_{I,J\in\{02,03,12,13\}}
   \det\!\big(\mathrm{diag}(M_0,M_1)[I,J]\big) P_I(z)P_J(w).
$$

The finite coefficient certificate uses the following cases.

- For $0<u\le1$ take the one-variable multiplier $R_*=1/(1-z)$. Every coefficient of $H(z,w)R_*(z)R_*(w)$ is determined by the cumulative sums at indices at most 5 in each variable.
- For $1\le u\le2$ use $R_*=1+z+(1-c)z^2$. The multiplied numerator has degree at most 7 in each variable.
- For $u\ge2$ use the same quartic $R$ from the ordinary positivity argument, and let $R_*=R/(1-(M-q)z^3)$. The new denominator $Q R_*$ has constant 1 and nonpositive higher coefficients. To see this, write $QR=1-(M-q)z^3-S(z)$ with $S$ coefficientwise nonnegative and zero constant term. Then $Q R_*=1-S(z)/(1-(M-q)z^3)$. For the numerator, check indices up to 9 in each variable. After index 9 in either variable each coefficient is $M-q>0$ times the coefficient three indices before it.

In all cases $QR_*$ has constant 1 and nonpositive higher coefficients, so coefficientwise nonnegativity of the multiplied numerator proves the assertion. In the large-$u$ case there are just three branches for $(q,k)$. Write $q_1=(2c^2-2c-2)/A$ and $q_2=(Acd-2c-2)/(A-c^2)$. The zero of $q_1$ for $u\ge2$ is $u_0=3+\sqrt5$. The sign of $q_1-q_2$ is the opposite of that of

$$
u^5-10u^4+34u^3-80u^2+85u-34.
$$
After $u=x+2$, the polynomial is $x^5-6x^3-36x^2-67x-40$, with one positive root by Descartes' rule and its opposite signs at $u=63/10,127/20$. Denote the resulting threshold by $u_1>u_0$. The branches are $(0,d)$ for $u\le u_0$, $(q_1,d)$ for $u_0\le u\le u_1$, and $(q_2,Ad+cq_2-c-1)$ for $u\ge u_1$. In the first branch, $Ad-2c\le0$ on $[2,21/4]$, as checked by the certificate. In the other two, use $(A-c^2)(q_1-q_2)=-c(Ad+cq_1-2c)$ and monotonicity of $Ad+cq-2c$ in $q$.

The script `verify-interpolation.py` checks the required finite coefficient inequalities by checking signs of coefficients in exact rational arithmetic. It uses the enlarged rational intervals $[2,21/4]$, $[26/5,127/20]$, and $[63/10,\infty)$ for the three branches above. For a bounded interval $[l,h]$ it substitutes $u=(l+hx)/(1+x)$ and clears the positive powers of $1+x$. For a half-line it uses $u=l+x$. After normalizing the sign of the denominator, each transformed numerator and denominator has nonnegative coefficients. The nonzero denominators are positive on $x>0$. Run the checker from this directory.

    uv run --offline --with sympy==1.14.0 python verify-interpolation.py

The inequalities at finite endpoints follow by continuity wherever the rational functions are defined.

The endpoint interlacing proof now applies to this class of weighted connected graphs, by the same induction. Deleting one endpoint either removes the distinguished edge entirely or gives a graph of the same type. For $0<\lambda\le1$, the degree still equals that of the underlying unweighted graph because no positive contribution to the leading coefficient vanishes. This proves real-rootedness for every interpolation parameter of either edge type.
