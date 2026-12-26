# Review of the lower bound and the small-weight extension

Agent-assisted mathematical review, 26 December 2026. **Pass** for both statements in [the addendum](../small.md). This extends the [earlier review](review.md) to all $0<t\le1$ with the effective bend. No Lean or Rocq verification.

I checked the lower bound at common nodes independently of the weight determinant. If $Nu,Nv\le2$, the positive lower estimate through $P_{N-1}$ follows from $(1-2/N)^2<1-4/N^2$. The [first expansion of the kernel](../../../even-axis/localize.md#2-two-expansions-of-the-kernel) then consists of positive terms, including the full term with $i=0$. Consequently if one radius is at most one, the other must exceed two.

For the remaining comparison, the loss from $P_k(1)=1$ through $k=N$ at radius at most one is at most $(1+1/N)/(2(1+\sqrt{1-1/N^2}))<.26$. At radius above two the derivative estimate divided by $M$ is below $1.82/\sqrt{8}<.644$. Since $M\ge131841$, we have

$$
.976\cdot.74-20/M>.72,\qquad
1.026\cdot.644+20/M<.662 .
$$

For $Nv>2$ and $r>1/2$, the bound on $|P_N(r)|/r$ is at most the larger of $.8/(.9\sqrt2)$ and $1.6/\sqrt{.43N}$, both below $.63$. Therefore the upper bound for $|g(r)/(rM)|$ in this case is $.644+.63\cdot6/M<.65$. For $Nv\le1$ the terms in $g(r)/(rM)$ have positive coefficients summing to $1+\delta/M$ and both normalized values are at least $.74$. These estimates contradict $F=g(r)/r$ in either possible ordering.

For $0<t<1/4$, the [variational definition](../../../path.md#1-statement) gives convexity and $z(0)=M$, so $\delta(t)\le t\delta(1)<6t$. The full vertical projection still satisfies its Wronskian identity since $L^2>0$. In both excluded regions $Nv>1$, giving $1/L<8/3$. The bound on $r/L$ from minimizing the quadratic in $t$ is independent of the lower cutoff on $t$. This recovers the terminal bounds and the small-column cancellation, and $T\ge 2N-1$ follows from $M\ge 2N-1$. In the horizontal band the discarded negative term is bounded above in magnitude by

$$
1.0001\cdot1.5(1+2/N^2)\frac43\frac8{3N^2}<.001.
$$

Thus the comparison requires no phase estimate for these weights. I checked the numerical margins by rational arithmetic at $N=513$, which suffices for the decreasing errors. The resulting restriction to radii strictly between 1 and 512 for $N\ge9460$ concerns possible triples. Exclusion of the remaining region is open.
