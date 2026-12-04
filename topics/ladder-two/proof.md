# Strict interlacing of two-edge ladder packing polynomials

ProgramComputer · December 4, 2026

## Theorem

On the two-row ladder with $n$ columns, a piece is a single edge or a connected set of two edges. Let $L_n(t)$ enumerate unordered vertex-disjoint packings of pieces by their number, allowing unused vertices. In particular $L_0=1$. Each $L_n$ has exactly $n$ simple negative zeros. The zeros of $L_n$ separate those of $L_{n+1}$ strictly.

This answers [Per Alexandersson’s two-row ladder question at cap two](https://github.com/PerAlexandersson/RealRooted/issues/2646). The edge weights are all one. The argument gives no conclusion at cap three.

## A six-state transfer

Record the occupancy of the current and following columns by pieces begun earlier. Use two bits per column, the low two bits for the current column, and identify masks differing by row exchange. With states $0,1,3,5,7,15$ the transition matrix is

$$
T=\begin{pmatrix}
1+t&4t&2t+t^2&2t&2t^2&t^2\\
1&t&t&t&0&0\\
1&0&0&0&0&0\\
0&1&t&0&t&0\\
0&1&0&0&0&0\\
0&0&1&0&0&0
\end{pmatrix}.
$$

To obtain a row, inspect the first free site in the current column. Mark it unused or place a piece containing it that avoids all previously processed sites. Repeat until that column is full, then shift by one column. Only three columns are needed since each piece has at most two edges. Every choice records its edge set. The first free site determines a unique choice in any fixed packing. This proves the multiplicities, and row exchange preserves the number of completions. Starting and ending empty enforces the boundary, so $L_n=(T^n)_{00}$. The empty packing contributes the constant one. Each piece uses at least two vertices and the $n$ rungs form a packing, giving degree $n$.

Write $F_n=L_n(-x)$. The empty-state cofactor and determinant of $I-zT$ at $t=-x$ give

$$
\sum_{n\ge0} F_n z^n=\frac{1+xz+xz^2-x^2z^3}{1-\sum_{j=1}^6 c_j z^j},
$$

where

$$
(c_1,\ldots,c_6)=(1-2x,-6x,-x+7x^2+x^3,x^2-x^3,x^3+x^4,-x^4).
$$

The [independent transfer computation](checks/review-check.py) reconstructs the matrix from the seven edges of a three-column window.

## A positive recurrence at stride two

Put $D_n=F_n^2-F_{n-1}F_{n+1}$ for $n\ge1$. Positivity on the whole positive axis would already fail at $D_1=x(6-x)$. We prove the inequality only as far as needed to trap all the zeros.

Let $C$ advance the column $(F_n,\ldots,F_{n+5})^{\mathsf T}$ by one. Its first five rows shift coordinates and its last row is $(c_6,\ldots,c_1)$. The wedge of consecutive columns advances at stride two by $A=\bigwedge^2(C^2)$. Up to sign, its first coordinate is $D_{n+1}$. Define $a_i$ by

$$
\det(I-zA)=1-\sum_{i=1}^{15}a_i z^i.
$$

Cayley–Hamilton yields $D_n=\sum_{i=1}^{15}a_i D_{n-2i}$ for $n\ge31$. Set

$$
r=a_1/2=2x^4+14x^3+8x^2+x,\qquad
b_1=r,\qquad b_i=a_i+r b_{i-1}\quad(2\le i\le15).
$$

The crucial finite fact is that **all fifteen $b_i$ have nonnegative coefficients**. With $E_n=D_n-rD_{n-2}$ for $n\ge3$, expansion and cancellation give

$$
E_n=\sum_{i=1}^{14} b_i E_{n-2i}+b_{15}D_{n-30}\qquad(n\ge31).
$$

Choose $B_0=B_1=2$, $B_2=B_3=12$, $B_4=B_5=25$ and $B_n=100$ thereafter. The other finite checks are

- $D_n>0$ on $(0,B_n]$ for $1\le n\le40$.
- $E_n>0$ on $(0,100]$ for $10\le n\le40$.

Together these imply $D_n>0$ on $(0,B_n]$ for every $n\ge1$. Indeed from $n=41$ onward every term in the recurrence for $E_n$ is nonnegative and the first is strictly positive. Now $D_n=E_n+rD_{n-2}>0$.

The [exact certificate](checks/certificate.py) computes the $a_i$ by Newton identities. If $p_j=\mathrm{tr}(C^j)$, then $\mathrm{tr}(A^j)=(p_{2j}^2-p_{4j})/2$ by summing pairwise products of eigenvalues with multiplicity. The independent checker computes the characteristic polynomial directly from the minors of $T^2$. For every interval sign check the polynomial either has nonnegative coefficients and is nonzero, or has only its highest coefficient negative. In the latter case the top two terms combine to $x^{d-1}(p_{d-1}+xp_d)$, whose parenthesis is positive at the right boundary and decreases with $x$. This uses exact integer arithmetic throughout.

## Keeping the roots inside the interval

Write $U_n=(-1)^n F_n(100)$, $G_n=U_n-133U_{n-1}$ and $d_i=(-1)^i c_i(100)$. Define $u_1=d_1-133$ and $u_i=d_i+133u_{i-1}$. Their values in order are

$$
66,\quad8178,\quad17774,\quad1373942,\quad81734286,\quad10770660038.
$$

The same telescoping gives $G_n=\sum_{i=1}^5u_iG_{n-i}+u_6U_{n-6}$ for $n\ge8$. Direct substitution gives $U_1=99$ and $G_2,\ldots,G_7>0$. Thus induction gives $U_n>0$ throughout. The six smaller boundary cases follow by substitution, so $(-1)^n F_n(B_n)>0$ for every $n$.

## Interlacing

The zero of $F_1=1-x$ lies in $(0,2)$. Suppose the zeros $x_1<\cdots<x_n$ of $F_n$ lie in $(0,B_n)$ and those of $F_{n-1}$ lie one per intervening gap. Since $F_{n-1}(0)=1$, its sign at $x_j$ is $(-1)^{j-1}$. The positive determinant there is $-F_{n-1}(x_j)F_{n+1}(x_j)$, so $F_{n+1}$ has sign $(-1)^j$ at $x_j$. Its signs at zero and $B_{n+1}$ are respectively positive and $(-1)^{n+1}$. The nondecreasing bounds therefore give $n+1$ disjoint open intervals with sign changes. The degree forces exactly one simple root in each. Reflection gives the assertion for $L_n$.
