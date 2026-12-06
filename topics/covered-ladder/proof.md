# Strict interlacing for unrestricted ladder packings

Let $L_n=P_2\square P_n$ have two rows and $n$ columns, without wraparound. A packing is an unordered family of pairwise vertex-disjoint nonempty connected edge sets, with no upper bound on their sizes. Every edge set counts separately. Define $P_n(t)$ by giving each piece weight $t$, including the empty packing with weight one.

**Theorem.** For every $n\ge1$, $P_n$ has $n$ simple negative roots. Each lies in a different open gap between successive roots of $P_{n+1}$.

## Four states

Union identifies packings with edge subsets. The nontrivial components recover the pieces, because any two incident edges in the union must belong to one piece. Thus $P_n$ is the covered components polynomial evaluated at $(1,1,t)$. Its constant term is one and its degree is $n$, since each piece uses at least two vertices and all rungs attain the bound.

Track the last column. The states in order are empty, one used vertex, two used in distinct components, and two used in the same component. Charge $t$ whenever a component leaves this frontier. For each old state enumerate the two new rails and the new rung, merging the components of every selected edge. A component no longer touching either new vertex can never grow again. The matrix with old states indexing rows is

$$
M=\begin{pmatrix}
1&2&1&4\\
t&1+t&1&2+2t\\
t^2&2t&1&(1+t)^2\\
t&2&0&4+t
\end{pmatrix}.
$$

Thus $P_0=1$ and $P_{n+1}=(1,0,0,1)M^n(1,t,t^2,t)^{\mathsf T}$. Put $F_n=P_n(-x)$. Multiplication gives $F_0=1$, $F_1=1-x$, $F_2=1-13x+2x^2$, $F_3=1-80x+44x^2-3x^3$ and

$$
F_{n+4}=(7-2x)F_{n+3}-(11+3x)F_{n+2}+(1+x)(x^2+7)F_{n+1}-2(1+x)^3F_n.
$$

The recurrence follows from the characteristic polynomial for $n\ge1$ and direct substitution for $n=0$.

## A four-step difference

Let $D_n=F_{n+1}^2-F_nF_{n+2}$. Let $C$ shift four consecutive values of $F$ by the recurrence. Define the six polynomials $q_j$ by

$$
\det(I-z(\bigwedge^2 C)^4)=1-\sum_{j=1}^6 q_j z^j.
$$

The minors of two consecutive four-vectors advance by the exterior square. Cayley–Hamilton gives $D_{n+24}=\sum_{j=1}^6 q_jD_{n+24-4j}$. The certificate checks this relation directly in all six minor coordinates. In particular

$$
q_1=467+3304x+4576x^2-3568x^3-1393x^4+204x^5+382x^6+4x^7+8x^8.
$$

The useful difference is $G_n=5D_{n+4}-3q_1D_n$. Put $B_1=2q_1$ and $B_j=5^jq_j+3q_1B_{j-1}$ for $2\le j\le6$. Cancellation gives

$$
5^5 G_{n+20}=\sum_{j=1}^5 5^{5-j}B_jG_{n+20-4j}+B_6 D_n.
$$

Use bounds $b_0=b_1=8$, $b_2=b_3=25$, $b_4=b_5=50$, $b_6=70$ and $b_n=105$ thereafter. The finite inequalities are

* $B_1,\ldots,B_6>0$ and $G_6,\ldots,G_{25}>0$ on $0<x\le105$.
* $D_n>0$ on $0<x\le b_{n+1}$ for $0\le n\le9$.

Here is a reproducible integer test for each sign. On $a<4x\le b$ set $y=(b-4x)/(4x-a)$. For each tested polynomial $p$ of degree $d$, expand

$$
(4+4y)^{d+1}p\left(\frac{b+ay}{4+4y}\right).
$$

All coefficients are nonnegative and the constant is positive. For each polynomial start at zero and end at four times its stated upper bound. The interior subdivision points in units of $4x$ are as follows.

| Polynomials | Interior points |
|---|---|
| $B_1$ | 7 |
| $B_2,B_5,B_6$ | 6 |
| $B_3,B_4$ | 5, 6 |
| $D_0$ | none |
| $D_1$ through $D_6$ | 12 |
| $D_7$ through $D_9$ | 10 |
| $G_6,G_7$ | 7 |
| $G_8$ through $G_{25}$ | 6 |

For fixed $0<x\le105$, simultaneous strong induction starting at six now gives $D_n,G_n>0$ for every $n\ge6$. For $n\ge10$ recover $D_n$ from $G_{n-4}$ and $D_{n-4}$. For $n\ge26$ use the displayed identity for $G_n$. Hence $D_n$ is positive throughout every required interval.

## Boundary and root induction

At $x=105$ put $U_n=(-1)^n F_n$. The first five values are $1,104,20686,2996174,477480886$. The recurrence becomes

$$
U_{n+4}=203U_{n+3}-326U_{n+2}-1169392U_{n+1}-2382032U_n.
$$

For $n\ge1$ the three successive ratios starting at $U_1$ exceed 135 and the inequality propagates because $203-326/135-1169392/135^2-2382032/135^3>135$. Direct substitution for lengths zero through six gives the moving boundary signs. Thus $(-1)^n F_n(b_n)>0$ for all $n$.

Starting with $1,1-x$, suppose the zeros of $F_n$ in increasing order are $y_1,\ldots,y_n$ below $b_n$ and those of $F_{n-1}$ strictly separate them. At $y_i$, positivity of $D_{n-1}$ forces $F_{n+1}$ to have sign $(-1)^i$, opposite to $F_{n-1}$. Since $F_{n+1}(0)=1$ and the right boundary has sign $(-1)^{n+1}$, there is a root in each of the $n+1$ open intervals. Degree forces simplicity and exhausts the roots. Negation gives the theorem.
