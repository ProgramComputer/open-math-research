# Strict interlacing for three-edge packings on two-row ladders

## Theorem

On the ordinary two-row ladder of length $n$, let $L_n(t)$ count unordered packings of pairwise vertex-disjoint connected edge sets of sizes one, two or three, with a factor $t$ per piece. Different edge sets count separately. Unused vertices are allowed. For all $n\ge1$, the polynomial $L_n$ has $n$ simple negative roots, one strictly inside each gap between successive roots of $L_{n+1}$.

This answers [Alexandersson’s November 24, 2026 question](https://github.com/PerAlexandersson/RealRooted/issues/2646) under “Two-row ladders” at cap three. The main step is a second-order difference of the adjacent determinants. The determinants can be negative far from the roots. We control them only on a sequence of intervals that contains the roots.

## Counting the packings

Number the sites of column $i$ by $2i,2i+1$, starting at zero. A piece in its leftmost column fits inside a window of four columns, since its horizontal extent cannot exceed its number of edges. Enumerate all subsets of one, two or three of the ten window edges that touch the first column and whose edges form a connected set under incidence. This gives 23 choices. In particular the four ways to omit one edge of a square remain distinct.

Write a packing as batches in order of starting column. The only possible batch of size two has one piece starting on the top alone and one on the bottom alone, in that order, with disjoint footprints. This order is unique. Conversely any such sequence avoiding earlier occupied sites and ending with no overhang gives exactly one packing. The exponent of $t$ is the total batch size.

Before placing a batch, store the occupied sites of the next three columns as a bit mask. Add the batch footprint, then discard the first two bits. Begin and end with mask zero. Identifying row swaps, the reachable masks in transfer order are

$$
0,1,3,5,7,\lbrace 13,15\rbrace,21,23,31,63.
$$

Masks 13 and 15 have the same continuation because no piece can start on the lone free site of 13 and both shift to 3. The resulting ten-state matrix $T$ is given explicitly in [the transfer](lean/Packing.lean). Its entries count legal batches by size. Thus $L_n=(T^n)_{00}$. The empty packing and the perfect matching of rungs give constant coefficient one and degree $n$, since every piece uses at least two sites.

Put $F_n=L_n(-x)$. Before substituting $t=-x$, the cofactor and determinant of $I-zT$ give

$$
\sum_{n\ge0}L_n(t)z^n=
\frac{1-tz-4tz^2-(t+t^2)z^3+t^3z^5+t^3z^6}
{1-\sum_{j=1}^{10} c_j(t)z^j},
$$

where the coefficients in increasing lag are

$$
\begin{aligned}
(&1+2t,13t,t(7+4t-t^2),t(1-t-4t^2),-t^2(2+11t+t^2),\\
 &-t^3(9+2t),-t^3(2-4t+t^2),2t^4,0,t^5).
\end{aligned}
$$

Equivalently, iterate the first coordinate of the transfer ten times and subtract the indicated combination of its earlier iterates. All ten coefficients vanish, as checked in [the recurrence proof](lean/PackingRecurrence.lean).

## A positive difference of adjacent determinants

Define

$$
D_n=F_n^2-F_{n-1}F_{n+1},\qquad
E_n=D_n-rD_{n-1}-sD_{n-2},\qquad r=10x,\quad s=x+x^4.
$$

Let $C$ advance the vector $(F_n,\ldots,F_{n+9})^{\mathsf T}$ using the ten lags at $-x$. Write

$$
\det(I-z\bigwedge^2 C)=1-\sum_{j=1}^{45} a_j z^j.
$$

The exterior square advances all two-row minors of consecutive vectors. In particular its first coordinate, up to sign, is $D_{n+1}$. Cayley–Hamilton gives the order-45 recurrence for $D_m$ whenever $m\ge46$.

Define $b_1=a_1-r$, $b_2=a_2-s+rb_1$ and $b_j=a_j+rb_{j-1}+sb_{j-2}$ for $3\le j\le45$. Multiplying out and cancelling yields

$$
E_m=\sum_{j=1}^{43} b_j E_{m-j}
+b_{44}(D_{m-44}-rD_{m-45})+b_{45}D_{m-45}.
$$

For $x>0$ every $b_j$ is strictly positive. The [integer certificate](checks/certificate.py) obtains the $a_j$ by Newton sums. If $p_k$ is the trace of $C^k$, the corresponding trace for the exterior square is $(p_k^2-p_{2k})/2$. Of the 45 nonzero polynomials $b_j$, only one has a negative coefficient, and

$$
b_4=x^6(x-1)^2+213x^6+702x^5+1188x^4+828x^3+27x^2.
$$

The certificate also checks the vector identity directly. Starting with the functional for $D_{n+1}$, advance once and subtract $r$ times the starting functional, then advance again and subtract $s$ times the starting functional. Call these functionals $v_0,v_1,v_2$ in order. From $v_2$, advance 43 times, subtracting $b_j v_2$ at step $j$. The result equals $b_{44}v_1+b_{45}v_0$ in all 45 coordinates. This is the identity used in [Lean](lean/LadderOrbit.lean).

## Confining the roots

Use $B_0=2$, $B_1=9$, $B_2=B_3=30$, $B_4=B_5=65$ and $B_n=140$ thereafter. The finite initial checks are

* $D_n(x)>0$ for $0<x\le B_n$ and $1\le n\le52$.
* $E_n(x)>0$ for all $x>0$ and $10\le n\le53$.

For the first check substitute $x=B_n u/(1+u)$ and clear the denominator to degree $2n$. The coefficients are nonnegative and the leading coefficient is positive, also checking the endpoint. For the second check every polynomial is nonzero with nonnegative coefficients. [Lean checks the initial signs](lean/LadderFinite.lean) directly using integer arithmetic.

For $0<x\le140$ start with $D_8,D_9>0$ and reconstruct $D_{10},\ldots,D_{53}$ successively from the positive differences. For $m\ge54$ the parenthesis in the recurrence for $E_m$ equals $E_{m-44}+sD_{m-46}>0$. Induction gives first $E_m>0$ and then $D_m>0$. Thus the determinant test holds on every required interval.

For the boundary signs put $U_n=(-1)^n F_n(140)$ and $V_n=U_n-168U_{n-1}$. Set $q_1=-c_1(-140)-168$ and $q_j=168q_{j-1}+(-1)^j c_j(-140)$ for $2\le j\le10$. All ten numbers are positive. Substitution gives

$$
V_m=\sum_{j=1}^9 q_j V_{m-j}+q_{10} U_{m-10}\qquad(m\ge12).
$$

The [boundary check](checks/boundary.py) verifies $U_1,\ldots,U_{11}>0$, $V_2,\ldots,V_{11}>0$ and the moving signs through length five. Induction yields $(-1)^n F_n(B_n)>0$ for every length.

Finally $F_0=1$ and $F_1=1-x$. Suppose $F_n$ has positive roots $y_1<\cdots<y_n<B_n$ strictly separated by the roots of $F_{n-1}$. At $y_i$, positivity of $D_n$ makes the sign of $F_{n+1}$ opposite to that of $F_{n-1}$, hence $(-1)^i$. Together with $F_{n+1}(0)=1$ and the boundary sign at $B_{n+1}$ this gives a root in each of $n+1$ disjoint open intervals. Degree forces simplicity and exhausts the roots. Negating the variable proves the theorem.

## A proposed classification fails at cap six

A separate follow-up in this project asked whether the all-length property holds exactly for $1\le s\le6$. **It does not.** Let $P$ count packings with at most six edges per piece on the ladder of length 89. Exact integer evaluation gives

$$
-14\cdot10^{279}<5^{176}\bigl((P')^2-PP''\bigr)(-33/5)<-13\cdot10^{279}.
$$

For a real-rooted polynomial the expression in parentheses is nonnegative by logarithmic differentiation. Thus cap six already permits nonreal roots. At lengths 84 and 85 the strict interlacing condition also fails. The [complete vectors, enumeration proof and exact checks](classification/README.md) give obstructions for every cap from 6 through 84. This finite computation is separate from the Lean proof above. At the time of the cap-three proof, caps four and five had been checked through width 100. The [later finite-cap classification](../ladder-caps/README.md) gives the all-width result.
