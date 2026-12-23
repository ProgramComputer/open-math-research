# Independent review of the ADMM dual objective bound

**Verdict.** The argument proves the first conjectured inequality after Example 3 for both moduli positive. I found no mathematical gap. The proposed scalar family attains equality. The 15 Lean modules cover the upper bound from the ADMM updates through the dual value. The sharpness example is a separate paper argument.

**Source.** M. Zamani, H. Abbaszadehpeivasti and E. de Klerk, [The exact worst-case convergence rate of the alternating direction method of multipliers](https://doi.org/10.1007/s10107-023-02037-0), *Mathematical Programming* **208** (2024), 243–276. I compared [Algorithm 1 and the standing assumptions, pp. 244–245](https://link.springer.com/content/pdf/10.1007/s10107-023-02037-0.pdf#page=2), [Definition 1 and (7), pp. 246–247](https://link.springer.com/content/pdf/10.1007/s10107-023-02037-0.pdf#page=4), [Theorem 3, p. 255](https://link.springer.com/content/pdf/10.1007/s10107-023-02037-0.pdf#page=13) and [the first conjecture, §3, p. 261](https://link.springer.com/content/pdf/10.1007/s10107-023-02037-0.pdf#page=19).

For $N\ge4$, $0\lt t\le c_1$, $c_2\gt0$ and $C=c_1c_2/(c_1+c_2)$ the target is

$$
D(\lambda^\star)-D(\lambda^N)
\le \frac{\Vert \lambda^0-\lambda^\star\Vert^2+t^2\Vert B(z^0-z^\star)\Vert^2}{4Nt+2C}.
$$

## Reconstruction

1. **Hypotheses and updates.** On each effective domain, expanding the quadratic in Definition 1 gives exactly `Relative`. Feasibility and strong duality with the given multiplier give the saddle inequality. Both block updates use the old multiplier. The first uses the old second block and the second uses the new first block. Both attain their minima. The multiplier then adds $t$ times the new residual. No domain condition on $z^0$, rank assumption, or bound $t\le c_2$ enters. The formal hypotheses allow general real inner product spaces and dispense with closedness.

2. **Supports.** Write $p_i=A(x^i-x^\star)$, $q_i=B(z^i-z^\star)$, $u_i=(\lambda^\star-\lambda^i)/t$, $d_i=q_i-q_{i-1}$ and $(a,b)=(c_1,c_2)/t$. Subtract the optimal block values, add the saddle multiplier paired with the centered images and divide by $t$ to get $F_i,G_i$. Segment tests at the minimizers give supporting slopes $u_i+d_i,u_i$ with curvatures $a,b$. Testing at the saddle gives the lower bounds. The update gives $u_{i-1}=u_i+p_i+q_i$. These imply every field of `Data`.

3. **Weighted sum.** I expanded the potential difference with the four consecutive support inequalities weighted by $k^2-1,k^2-k,k^2+k,k^2$. The coefficient $2k^2-3k-1$ is negative at $k=1$. The first-pair identity combines that term with the retained square and the initial terms to start the variation sum $M$ at $2\Vert p_2-p_N\Vert^2$. For $k\ge2$ the coefficient dominates $2(k-2)^2$. With $E=\sum_{i=1}^N p_i$, $J=\sum_{i=1}^N q_i$ and $U=p_1-p_N$, the deviation $E-Np_N-U$ equals $p_2-p_N-\sum_{k=2}^{N-1}(k-2)(p_{k+1}-p_k)$. Cauchy gives $2\Vert E-Np_N-U\Vert^2\le(N-2)M$, counting the initial vector and the $N-3$ increments from $k=3$.

4. **Closing the estimate.** Put $R=p_N+q_N$, $H=C/t$, $Y=\Vert u_0\Vert^2+\Vert q_0\Vert^2$, $s=b/(a+b)$ and $h=s/(N-s)$. Adding the two first-block support inequalities between iterations $1$ and $N$ gives $\langle U,aU+p_1+d_N+q_0\rangle\le\langle U,E+J\rangle$. I checked the shifted Cauchy estimate and the square $\Vert hU+d_N\Vert^2$. They use $h\le1/3$, $N-2+(2+h)^2\le2N$ and $(N-1)^2-2N\ge1$, valid even at $N=4$. Combining the mean and endpoint curvature squares with the initial energy squares leaves, for $L=\langle u_N,R\rangle-F_N-G_N+\Vert d_N\Vert^2/2$,

$$
4NL+\frac H{N+H}\left(\Vert u_0-NR\Vert^2+\Vert q_0\Vert^2\right)+NH\Vert R\Vert^2\le Y.
$$

The last two terms sum to $HY/(2N+H)$ plus $NH(\Vert u_0-(2N+H)R\Vert^2+\Vert q_0\Vert^2)/((N+H)(2N+H))$. Thus $(4N+2H)L\le Y$.

5. **Endpoint.** For an arbitrary first-block image increment $w$, the loss $-\langle d_N,w\rangle-a\Vert w\Vert^2/2$ is at most $\Vert d_N\Vert^2/2$ since $a\ge1$. The second support has no displacement. Hence $tL$ bounds the gap to every unaugmented Lagrangian value. Rescaling yields `Admm.dual_comparison`. The saddle pair witnesses nonemptiness at both multipliers and the minimum at $\lambda^\star$. The comparison supplies a common lower bound at $\lambda^N$. Thus `dualGap_iff` and `Admm.dual_resolution` give the actual finite infimum difference, agreeing with the paper's minimum whenever attained.

## Equality check

Take $A=B=1$, right side zero, $r\gt0$, $X=Cr/c_1$, $Z=Cr/c_2$, $z^0=0$, $\lambda^0=-(2Nt+C)r$. The two objectives $c_i v^2/2+2Ntr(v-T)_+$ with $T=X,Z$ respectively are closed and strongly convex, with saddle point $(0,0,0)$. We have $X+Z=r$ and $c_1 X=c_2 Z=Cr$. Both kink subdifferentials equal $[Cr,(C+2Nt)r]$. At the first $x$ update the required slope is $(C+2Nt)r-tX$, inside this interval. At every $z$ update and each later $x$ update it is $(C+(2N-k)t)r$ at iteration $k$. Induction gives the unique block outputs $X,Z$ and $\lambda^k=-(C+(2N-k)t)r$. Both kinks minimize their unaugmented blocks at $\lambda^N$. Hence $D(0)=0$ and $D(\lambda^N)=Cr^2/2+\lambda^N r=-(Nt+C/2)r^2$, giving equality.

**Review scope.** I inspected all 15 anonymized Lean sources and independently expanded the main identities as exact scalar polynomials, which checks the inner product identities coordinatewise on the finite span. I did not run a Lean build, audit exported axioms, replay a kernel or review a manuscript. SHA-256 of the reviewed sources concatenated in bytewise filename order was `a68a98b6ef2b9ea7381d6290383d10ea1666ea138652315d5ac628358ee905c1`.

Signed by an independent agent-assisted reviewer, 23 December 2026.
