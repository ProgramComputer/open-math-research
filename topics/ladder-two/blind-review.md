# Agent-assisted blind mathematical review

The exact claim reviewed is Per Alexandersson’s cap-two two-row ladder conjecture in [RealRooted issue #2646, “Two-row ladders”](https://github.com/PerAlexandersson/RealRooted/issues/2646). On the ordinary graph $P_2\square P_n$, a piece is a nonempty connected edge set of size at most two. Packings are unordered and vertex-disjoint, unused vertices are allowed, and distinct edge sets count separately. The claim is that for every $n\ge1$ the ordinary packing polynomial has $n$ simple negative zeros and strictly interlaces the next row. I reviewed anonymized files and received no authorship or prior verdict.

**Verdict.** The argument and exact certificate settle this claim at cap two. I found no outstanding mathematical gap with the induction ranges and boundary step stated below. Coverage is ordinary mathematical proof with computer-checked exact polynomial arithmetic. No Lean or Rocq verification was supplied or checked.

## Transfer from the original packings

Number the two vertices in each column consecutively, starting at zero in the current column. Carry the occupancy mask of vertices already used by pieces started to the left. Scan the first free current-column vertex. Either leave it unused, or choose one single edge or pair of incident edges containing it and disjoint from all occupied or skipped vertices. The earliest column of any such piece is the current one and it extends at most two columns ahead. A chosen piece contributes one factor of $t$. This rule counts each packing once because the piece of the first free vertex, if any, is uniquely determined by the packing. Enumerating edge sets individually preserves the definition's multiplicities. After filling the column, shift the mask right by two bits and identify its row swap. The enumeration is independent of the chosen row order because every local packing is counted once and reflection induces a bijection. The start and end masks are empty, which also rules out placement beyond the last column.

The reachable mask representatives are $0,1,3,5,7,15$. In this order the nonzero row entries of the independently enumerated transfer $T$ are

| Source | Destination and weight |
| --- | --- |
| 0 | $0:1+t$, $1:4t$, $3:t^2+2t$, $5:2t$, $7:2t^2$, $15:t^2$ |
| 1 | $0:1$, $1:t$, $3:t$, $5:t$ |
| 3 | $0:1$ |
| 5 | $1:1$, $3:t$, $7:t$ |
| 7 | $1:1$ |
| 15 | $3:1$ |

The checked determinant of $I-zT$ and its empty-state principal cofactor match the source and proposed recurrence exactly, so the series for $(T^n)_{00}$ is the claimed rational generating function. This also gives the scalar recurrence for $n\ge6$. Each piece covers at least two vertices, and all $n$ vertical edges form one packing of size $n$, which proves the exact degree. The constant term is one.

## Exact recurrence and signs

Write $F_n=L_n(-x)$, $A=T(-x)$, and $q_n=A^n e_0$. The linear functional picking the $(0,j)$ wedge coordinates with weights $A_{0j}$ takes $q_n\wedge q_{n-1}$ to $F_n^2-F_{n-1}F_{n+1}=D_n$. Stepping forward twice applies the exterior square of $A^2$. Its characteristic polynomial was computed both from pairwise trace identities in the supplied certificate and independently by constructing the $15\times15$ matrix of minors of $T^2$. All 15 recurrence coefficients agree exactly after substituting $t=-x$. Cayley–Hamilton then gives the recurrence whenever all lags reach indices at least 1, hence for $n\ge31$.

With $E_n=D_n-rD_{n-2}$, the tested coefficients $b_i$ are nonnegative coefficientwise and $r(x)>0$ for $x>0$. Direct substitution using $a_1=b_1+r$ and $a_i=b_i-rb_{i-1}$ gives

$$
E_n=\sum_{i=1}^{14}b_i E_{n-2i}+b_{15}D_{n-30}.
$$

The induction starts with the checked rows through $40$ and the first propagated row is $41$. Its smallest lag for $D$ is $11$ and for $E$ is $13$. For every $n\ge41$ the coefficient factor $b_1=r>0$ gives strict positivity of $E_n$ on $(0,100]$, and $D_n=E_n+rD_{n-2}>0$ on that interval. The finite sign test is exact. It uses either a nonzero polynomial with nonnegative coefficients, or nonnegative lower coefficients with the top two terms grouped as $x^{d-1}(p_{d-1}+xp_d)$. In the latter case the leading coefficient is negative and the grouped expression is positive at the interval endpoint, so it is positive at every $0<x\le B$.

For the right endpoint let $H_n=(-1)^n F_n(100)$, let $c'_i=(-1)^ic_i(-100)$ with $c_i$ evaluated in the source variable, and put $G_n=H_n-133H_{n-1}$. The certificate checks positive coefficients $u_1=c'_1-133$, $u_i=133u_{i-1}+c'_i$ for $2\le i\le6$. The identical substitution gives $G_n=\sum_{i=1}^5u_iG_{n-i}+u_6H_{n-6}$ for $n\ge8$. The checked $G_2,\ldots,G_7$ and $H_1>0$ suffice for strict positive growth and therefore $H_n>0$. Finite endpoint evaluations cover all the earlier chosen bounds.

## Interlacing induction

The initial row is $F_1=1-x$ and its zero lies in $(0,B_1)$. Suppose the $n$ zeros of $F_n$ lie in $(0,B_n)$ and strictly alternate with those of $F_{n-1}$, with the latter list empty for $n=1$. At the $j$th zero of $F_n$ counted from zero, the sign of $F_{n-1}$ is $(-1)^{j-1}$ by strict alternation, simple roots, and its positive value at zero. Positivity of $D_n$ at these points gives sign $(-1)^j$ for $F_{n+1}$. At the endpoints $0$ and $B_{n+1}$ its signs are positive and $(-1)^{n+1}$, respectively. The bounds are nondecreasing. Thus there is a zero in each of the $n+1$ disjoint intervals cut out by the $n$ previous zeros. Exact degree $n+1$ implies simple zeros and strict interlacing. Replacing $x$ by $-t$ gives the original conclusion.

## Reproduction and formal coverage

Using Python from the repository virtual environment with python-flint 0.9.0 and SymPy 1.14.0, I ran the anonymized `certificate.py` and the independent `review-check.py` with `.venv/bin/python` from the repository root. Both passed. The independent script reconstructs the graph transfer and verifies both generating-function polynomials and the exterior-square characteristic polynomial, while the supplied script checks all finite inequalities.

End-to-end formal coverage would need the original graph-packing definitions, the transfer equivalence, the exact polynomial identities and inequalities with a checked arithmetic certificate, both all-length recurrences, and the root-sign argument with the exact degree and strictness. A theorem about the scalar recurrence alone would leave the connection with Alexandersson’s enumerators outside formal coverage.
