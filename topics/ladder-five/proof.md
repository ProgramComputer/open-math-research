# Strict interlacing for cap-five ladders

On the ordinary two-row ladder of length $n$, let $P_n(t)$ count unordered packings of vertex-disjoint nonempty connected edge sets of at most five edges. Give each piece weight $t$. Two different edge sets on the same vertices are different choices. Unused vertices have weight one.

**Theorem.** For every $n\ge1$, the polynomial $P_n$ has $n$ simple negative roots, one in each gap between consecutive roots of $P_{n+1}$.

## From packings to a sequence

Union identifies packings with edge subsets whose nontrivial components have at most five edges. The inverse takes those components, since incident edges must belong to the same piece. Let $F_n(x)=P_n(-x)$. Its degree is $n$ because every piece needs two vertices and taking every rung gives $n$ pieces. Its constant term is one.

At a vertical cut retain the two most recent vertices. Record either the sizes in edges of the two distinct components touching them (zero for an unused vertex) or the size of their common component. The two separate sizes may be sorted because reflection permutes the continuations. For each old state enumerate the eight subsets of the two new rails and new rung. Merge incident components and reject sizes over five. Multiply by $-x$ for each nonempty component leaving the frontier. No later edge can reach such a component. Begin with either choice of the first rung and finish by closing the remaining components.

The [exact checker](verify.py) constructs the 26 reachable states and their transfer $T$. It computes $\det(I-zT)$ from traces by Newton identities. Its degree is 21. Write it as $1-\sum_{j=1}^{21}c_j z^j$. Cayley–Hamilton gives

$$
F_n=\sum_{j=1}^{21}c_j F_{n-j}
$$

for $n\ge27$ since the transfer starts at length one. Direct checks at lengths 21 through 26 give the recurrence for all $n\ge21$, with $F_0=1$. An alternative certificate verifies the 21-step identity on the initial row vector of the transfer and checks length 21 separately.

## A positive difference of determinants

Write $D_n=F_n^2-F_{n-1}F_{n+1}$ for $n\ge1$. For the companion matrix $C$ advancing 21 consecutive values, the minors of two consecutive vectors advance by $M=\bigwedge^2 C$ of dimension 210. One minor up to sign is $D_n$. For stride $k$ put

$$
\det(I-zM^k)=1-\sum_{j=1}^{210}a_j z^j.
$$

The checker uses $\mathrm{tr}(M^i)=((\mathrm{tr}(C^i))^2-\mathrm{tr}(C^{2i}))/2$. This follows by summing the principal two-row minors of $C^i$. Cayley–Hamilton gives $D_n=\sum_{j=1}^{210}a_jD_{n-jk}$ for $n\ge1+210k$. Equivalently, one can verify 210 consecutive instances starting at $1+210k$. The residual is a fixed linear combination of shifts of a coordinate of the same matrix orbit, so it satisfies the characteristic recurrence of $M$.

For each interval in the table choose nonnegative $r,s$ as indicated. The first endpoint is excluded and the second included.

| Interval | $k$ | $16r$ | $16s$ |
|---|---:|---|---|
| $(0,1/16]$ | 2 | $1280x$ | $192x$ |
| $(1/16,3]$ | 2 | $0$ | $480000x^3$ |
| $(3,8]$ | 2 | $0$ | $480000x^3$ |
| $(8,108]$ | 1 | $128x$ | $8x^4$ |

Put $E_n=D_n-rD_{n-k}-sD_{n-2k}$ and set $b_{-1}=0$, $b_0=-1$, $b_j=a_j+r b_{j-1}+s b_{j-2}$. Expanding and cancelling gives

$$
E_n=\sum_{j=1}^{208}b_jE_{n-jk}+b_{209}(D_{n-209k}-rD_{n-210k})+b_{210}D_{n-210k}.
$$

The finite tests are $b_j>0$ for $1\le j\le210$, $D_n>0$ for $8\le n<8+2k$ and $E_n>0$ for $8+2k\le n<8+212k$. At $n\ge8+212k$ the parenthesis equals $E_{n-209k}+sD_{n-211k}$. All required indices are earlier and within range. By induction $E_n$ is positive and so is $D_n$ after restoring the two subtracted terms. This gives $D_n>0$ for all $n\ge8$ and $0<x\le108$.

For $n=1,\ldots,7$ use upper bounds $B_n=2,7,13,19,26,32,37$ respectively. Set $B_n=108$ thereafter. The checker also verifies $D_n>0$ on $(0,B_n]$ for these first seven indices. Split the intervals for indices five, six and seven at 21, 17 and 24 respectively. In all 2,334 sign tests, clear the positive denominators. On $(a/b,c/d]$ substitute $x=(c+ay)/(d+by)$ with $y\ge0$ and multiply by $(d+by)^e$ for a degree bound $e$. Every resulting coefficient is nonnegative and the constant term is positive, so the signs hold throughout.

## Closing the two outside gaps

The finite signs $(-1)^nF_n(B_n)>0$ for $1\le n\le7$ follow by direct evaluation. At 108 put $U_n=(-1)^nF_n(108)$. Let $d_j$ be its 21 recurrence lags at stride three, obtained from the third power of the signed companion matrix. Put $q=3189864$, $V_n=U_n-qU_{n-3}$, $g_0=-1$, $g_j=d_j+qg_{j-1}$. As before,

$$
V_n=\sum_{j=1}^{20}g_j V_{n-3j}+g_{21}U_{n-63}.
$$

The checker obtains $g_j>0$ for $1\le j\le21$, $U_n>0$ for $0\le n\le65$ and $V_n>0$ for $3\le n\le65$. Induction from 66 gives the remaining signs.

Begin with $F_0=1$ and $F_1=1-x$. Suppose the $n$ roots of $F_n$ in increasing order lie in $(0,B_n)$ and are separated by the roots of $F_{n-1}$. At root number $i$, $D_n>0$ forces $F_{n+1}$ to have sign $(-1)^i$, opposite to $F_{n-1}$. Since $F_{n+1}(0)=1$ and its sign at $B_{n+1}\ge B_n$ is $(-1)^{n+1}$, each of the $n+1$ gaps including the two outer gaps contains a root. Degree forces simplicity and exhausts the roots. Negating the roots proves the theorem.
