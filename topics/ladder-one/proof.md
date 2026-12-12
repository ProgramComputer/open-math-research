# Deleting a terminal column strictly interlaces the ladder matching polynomials

Let $L_n=P_2\square P_n$ be the ladder with $n$ columns. Let $P_n(t)$ be the sum of $t^{|M|}$ over matchings of $L_n$, including the empty matching. For every $n\ge1$, $P_n$ has $n$ simple negative zeros, with one zero in every gap between consecutive zeros of $P_{n+1}$.

## Counting matchings

Scan the columns from left to right. The incoming rail edges occupy zero, one or two of the current vertices. A single occupied vertex can be on either side, with the same counts of continuations. Charge every chosen rung and every outgoing rail a factor $t$. From the empty state a rung or an unused column stays empty, two choices use one outgoing rail and one choice uses both. From the single state one can leave the free vertex unused or use its outgoing rail. From the double state only the empty outgoing choice is allowed. Therefore $P_n=(T^n)_{00}$ for

$$
T=\begin{pmatrix}1+t&2t&t^2\cr 1&t&0\cr 1&0&0\end{pmatrix}.
$$

Its characteristic polynomial gives $P_{n+3}=(1+2t)P_{n+2}+tP_{n+1}-t^3P_n$, starting with $1$, $1+t$ and $1+4t+2t^2$. This is the classical ladder matching recurrence. Every edge covers two vertices and the rungs form a perfect matching, so $\deg P_n=n$. Also $P_n(0)=1$.

## The consecutive determinant

Put $Q_n(x)=x^nP_n(-1/x)$ and $D_j(x)=Q_j(x)^2-Q_{j-1}(x)Q_{j+1}(x)$ for $j\ge1$. The $Q_n$ are monic, with initial rows $1$, $x-1$, $x^2-4x+2$. The determinant recurrence follows by eliminating three consecutive rows.

$$
\begin{aligned}
Q_{n+3}&=(x-2)Q_{n+2}-xQ_{n+1}+Q_n,\\
D_{j+3}&=xD_{j+2}+(2-x)D_{j+1}+D_j .
\end{aligned}
$$

For the second identity one can substitute the first recurrence three times and expand. Alternatively, advance two consecutive triples by the companion matrix of the first recurrence. The three signed minors then advance by its second exterior power, whose characteristic polynomial is $z^3-xz^2-(2-x)z-1$. We will prove $D_j(x)\gt 0$ on $x\ge1/B_j$, where the nondecreasing bounds are

$$
B_0=1,\quad B_1=3/2,\quad B_2=B_3=4,\quad B_4=B_5=8,\quad B_j=20\quad(j\ge6).
$$

For $x\ge1$, the first determinant is $2x-1\gt 0$. The next two differences are $D_2-D_1=2(x-1)^2$ and $D_3-D_2=2(x-1)^3+2x$. The recurrence yields

$$
D_{j+3}-D_{j+2}=(x-1)(D_{j+2}-D_{j+1})+D_{j+1}+D_j.
$$

Induction gives positivity at every index. On $1/B_j\le x\le1$, the following finite calculation supplies the first eight certificates. For $a=1/B_j$, the table gives the minimum over $0\le k\le j$ of

$$
\frac{[z^k]\bigl((1+z)^jD_j((a+z)/(1+z))\bigr)}{\binom jk}.
$$

| $j$ | $a$ | Minimum |
|---|---|---|
| 1 | $2/3$ | $1/3$ |
| 2 | $1/4$ | $1/4$ |
| 3 | $1/4$ | $9/32$ |
| 4 | $1/8$ | $409/1024$ |
| 5 | $1/8$ | $4705/16384$ |
| 6 | $1/20$ | $2493767/3200000$ |
| 7 | $1/20$ | $13000281/640000000$ |
| 8 | $1/20$ | $16512811061/12800000000$ |

For $z\ge0$ the expression after division by $(1+z)^j$ is a weighted average of these coefficients. It remains positive at $x=1$ by the positive coefficient of its highest power. The table follows from the two displayed recurrences by integer arithmetic. On $1/20\le x\le1$ all three recurrence coefficients for $D$ are positive. Induction from $D_6,D_7,D_8$ now proves the stated bound for every $j$. [Exact finite calculation](verify.py)

## Signs at the other ends of the intervals

We need $(-1)^jQ_j(1/B_j)\gt 0$. For $j\le5$, substitute in the initial polynomials and the recurrence. For the remaining indices put $R_j=(-1)^jQ_j(1/20)$. Then

$$
R_{j+3}=\frac{39}{20}R_{j+2}-\frac1{20}R_{j+1}-R_j.
$$

Directly $R_1=19/20\gt 0$, $R_2\ge5R_1/4$ and $R_3\ge5R_2/4$. If two consecutive ratios are at least $5/4$, the recurrence gives the next ratio at least $39/20-(1/20)(4/5)-(4/5)^2=127/100\gt 5/4$. This proves the boundary signs in every row.

## Interlacing

Let $\Delta_j(t)=P_j(t)^2-P_{j-1}(t)P_{j+1}(t)$. At $0\lt y\le B_j$ we have $\Delta_j(-y)=y^{2j}D_j(1/y)\gt 0$. Also $(-1)^jP_j(-B_j)\gt 0$ by the boundary signs.

The zero of $P_1$ is $-1$. Inductively suppose that the positive magnitudes of the $j$ zeros of $P_j$ lie below $B_j$ and alternate strictly with those of $P_{j-1}$. At each zero of $P_j$, positivity of $\Delta_j$ gives $P_{j-1}P_{j+1}\lt 0$. As the magnitudes increase from zero, $P_{j-1}$ has signs $+,-,+,\ldots$ at the $j$ test points, because it has constant term one and one simple zero in each intervening gap. The opposite signs for $P_{j+1}$ alternate with its positive value at zero and its sign $(-1)^{j+1}$ at $-B_{j+1}$. Since $B_{j+1}\ge B_j$, the intermediate value theorem gives $j+1$ disjoint open intervals containing zeros of $P_{j+1}$. Its degree is $j+1$, so each zero is simple and the list is complete. This proves the theorem from the matching definition.
