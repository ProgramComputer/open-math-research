# Peak contraction for a finite binomial mixture

Let $g_{n,d}=\sum_i w_i\binom nd x_i^d(1-x_i)^{n-d}$ for a finite family with $w_i\ge0$ and $0\le x_i\le1$. Let $a_{n,d}$ be the same sum with an extra factor $x_i$. The largest mass over all ranks $0\le d\le n$ is nonincreasing in $n$. The weights can be unnormalized and the family can be empty. The result includes the degenerate atoms at $x_i=0$ and $x_i=1$. [Lean theorem](BinomialMixtureContraction.lean)

For adjacent ranks $d,d+1$ in a row of size $n$, set $c_i=w_i x_i^d(1-x_i)^{n-d-1}$. Let $S$, $A$, and $B$ be the sums of $c_i$, $c_i x_i$, and $c_i x_i^2$, respectively. After factoring the two binomial coefficients, the cross inequality $a_{n,d}g_{n,d+1}\le a_{n,d+1}g_{n,d}$ becomes $(A-B)A\le B(S-A)$. This is weighted Cauchy–Schwarz, $A^2\le SB$. The cross inequality is the division-free form of increasing conditional success probabilities.

At an interior rank the Bernoulli recurrence gives

$$
g_{n+1,d+1}=g_{n,d+1}-a_{n,d+1}+a_{n,d}.
$$

Write $u=g_{n,d}$, $v=g_{n,d+1}$, $a=a_{n,d}$, and $b=a_{n,d+1}$. For $u\le v$, the cross inequality gives $a\le b$ when $v>0$. For $u\ge v$ and $u>0$, multiplying the recurrence by $u$ gives $u(v-b+a)\le uv+a(u-v)\le u^2$, since $a\le u$. The zero cases follow from nonnegativity. Each new boundary mass decreases directly from its old boundary mass. This proves contraction for one step and therefore for any later row.

For the finite exterior certificate, use equal weights on the mesh $x_j=j/p$ with $1\le j<p$. The lemma transfers an exact bound on all ranks at one row to every later row with that mesh. The endpoint certificate and its application to the original permutation coefficients use separate arguments.
