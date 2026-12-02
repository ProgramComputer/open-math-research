# High-angle determinant from the principal pair

Let $E_{m,k}$ be the original strict-excedance enumerator over permutations whose cycles all have length at least $k$. For an angle $0\lt \theta\le\pi/2$, put $S=\sin\theta$, $R=\pi/S$, and $t=-\exp(-R\cos\theta)$. Set $F_m=R^m E_{m,k}(t)/(m!(1-t)^m)$. The following estimate covers the high-angle part of the nine archived cutoff-13 pairs and uses one set of bounds throughout its domain. It is a different estimate for a sector of the previously proved high-angle result. [Earlier high-angle estimate](../bounded-aspect/high-251.md) · [Checked finite pole identity](../lean/paired-profile/ActualWindowParts.lean) · [Limit on the original rows](../lean/paired-profile/RepositoryFourErrorDeterminant.lean)

**Theorem.** If $k\ge13$, $n\ge19k$, and $S\ge5/13$, then

$$
\frac{k}{S}\left(\sin((n+1)\theta) F_n-\sin(n\theta)F_{n+1}\right)\gt \frac1{20}.
$$

## Pole and numerator bounds

Index poles by signed odd integers $p$. Write $w_p=\cos\theta+ipS$ and $\rho_p=|w_p|^{-1}$. The poles $p=\pm1$ have $\rho_p=1$. For $P=|p|\ge3$, use

$$
|w_p|^2=1+(P^2-1)S^2\ge\frac{369}{169}\frac{P}{3}.
$$

The last inequality follows by multiplying by 169 and reducing to $(P-3)(25P-48)\ge0$. It gives $\rho_p\le7/10$. For the twelfth power, isolate $P=3$. For $P\ge5$, bound $(3/P)^6$ by $(3/5)^4(3/P)^2$. The sum of $4/(2j+3)^2$ for $j\ge0$ is at most one by comparison with $1/(j+1)-1/(j+2)$. After its first term, the sum is at most $5/9$. Thus

$$
\sum_{|p|\ge3}\rho_p^{12}\le
2\left(\frac{169}{369}\right)^6\left(1+\frac{729}{2500}\frac59\right)\lt \frac1{45},
\qquad
\sum_{|p|\ge3}\rho_p^{13}\lt \frac1{60}.
$$

The sums run over signed odd poles only. The second inequality uses $\rho_p\le7/10$ in the first.

Let $d_s$ be the probability of all cycle lengths being at least $k$, and let $b_s$ be the difference of adjacent cutoff weights, with the weights set to zero below $k$. The first atom is $b_k=1/k$. For $jk\lt s\le(j+1)k$ with $j\ge1$, the numerator bound gives $|b_s|\le1/(j!k^2)$. In the first such block this follows from the reciprocal formula and the atom at $2k$. Subsequent blocks satisfy the stronger bound with a factor $1/2$. Thus $k\sum_s|b_s|\le e\lt 11/4$. For $\mu=9/8$ and $B(s)=\lceil4s/k\rceil$, the same blocks give

$$
k\sum_s|b_s|\mu^{B(s)}\le\sum_{j\ge0}\frac{2^{j+1}}{j!}=2e^2\lt 16,
$$

since $\mu^{4(j+1)}\le2^{j+1}$. Also $0\le k d_r\le1$ for every positive $r$, and $k d_n\gt 547/1000$ for $n\ge3k$. The recurrence $s b_s=d_{s-k}-d_{s-1}$ for $s\gt k$ gives $k|b_s|\le1/s$. [Probability bands](../lean/probability-bands/RepositoryProbabilityBands.lean) · [Numerator variation](../lean/paired-profile/CycleNumeratorVariation.lean) · [Tilted numerator proof](../lean/paired-profile/TiltedNumeratorMass.lean)

## Occupied coefficients and the determinant

In a finite symmetric pole window containing the principal pair, let $c_{a,t}$ be the degree-$t$ coefficient of the occupied product for distinguished pole $a$. Thus $c_{a,0}=1$. Each primitive at a different pole $p$ has degree-$s$ coefficient with norm $|b_s|\rho_p^{s-1}/(S|p-a|)$. The normalized sine load satisfies $kS\ge5$ and distinct odd indices differ by at least two. Since $s\ge k\ge13$, the total unweighted primitive masses are bounded by $253/900$ at either principal pole and $1001/1800$ at any pole. These constants are $(11/4)(1+1/45)/10$ and $(11/4)(2+1/45)/10$. At tilt $\mu^{B(s)}$ the all-pole bound is $728/225=16(2+1/45)/10$. [Exact primitive coefficient](../lean/sine-comparison/LiteralBin.lean)

Expand the products and take absolute values. The sum of absolute coefficients, through any degree, is bounded by the product of one plus the primitive masses. The product is at most the exponential of their sum. The inequalities $e^{253/900}\le4/3$ and $e^{1001/1800}\le9/5$ follow from $e^u\le(1-u/8)^{-8}$ for $0\le u\lt 8$. This last bound applies $e^v\le1/(1-v)$ to $v=u/8$. The tilted product is at most $e^{728/225}\le e^{13/4}\lt 28$, using $e\lt 11/4$ and $e^{1/4}\le4/3$. The positive-degree absolute mass is consequently at most $1/3$ at a principal pole. At the isolated cutoff degree $t=n+1-k\ge18k$, each marking in the tilted product has total bin at least $4t/k\ge72$. Hence $|c_{a,n+1-k}|\le28/\mu^{72}\lt 1/160$. [Marked coefficient comparison](../lean/paired-profile/MarkedCoefficientComparison.lean) · [Product exponential bound](../lean/paired-profile/BinCostTail.lean)

The finite-window determinant identity has a principal real contribution

$$
2k\mathrm{Re}\left(\sum_{t=0}^{n} d_{n-t}w_1^t c_{1,t}\right),
$$

where the cutoff weight is zero when $n-t\lt k$. Its degree-zero term is $2kd_n$. The principal deficit from positive degrees is at most $2/3$, since $k d_{n-t}\le1$ and $|w_1|=1$. The remaining three costs have the following bounds.

- For the nonprincipal value term, put $r=n-t\ge k$. The angular bracket has norm at most $|w_a|+1$. Combining it with $\rho_a^{r+1}$ gives at most $2\rho_a^k$. Summing with the mass cap $9/5$, the cutoff weight bound, and $1/S\le13/5$ gives a cost of at most $2(13/5)(9/5)/60$.
- The ordinary numerator difference at degree $s=n+1-t\gt k$ has $k|b_s|\le1/s$. At a principal pole the term of degree $t=0$ costs at most $1/((n+1)S)\le1/95$. Positive degrees at that pole cost at most $(1/5)(1/3)$, since $sS\ge kS\ge5$. The two principal poles and the far sum together cost at most $2/95+2/15+(9/5)/(5\cdot60)$.
- The isolated numerator difference at $s=k$ has $k b_k=1$. The bound $1/160$ for $|c_{a,n+1-k}|$, together with the pole sum for power $k$, gives a cost of at most $(13/5)(2+1/60)/160$.

The exact finite determinant split includes all three costs with their stated signs and normalization. The resulting lower bound, uniform in the finite window, is strictly greater than

$$
2\frac{547}{1000}-\frac23-2\frac{13}{5}\frac95\frac1{60}
 -\left(\frac2{95}+\frac2{15}+\frac{9/5}{5\cdot60}\right)
 -\frac{13}{5}\frac{2+1/60}{160}=\frac{71297}{912000}\gt \frac1{20}.
$$

Passing to the original-row determinant limit preserves the lower bound by $71297/912000$, so the asserted strict margin holds. [Principal phase cancellation](../lean/paired-profile/ActualPrincipalPair.lean) · [Exact error partition](../lean/paired-profile/ActualWindowError.lean) · [Original-row limit](../lean/paired-profile/RepositoryFourErrorDeterminant.lean)

At an integer phase the old reduced row has strict sign $(-1)^{j+1}$. At an old zero strictly inside phase cell $j$ the actual reduced successor has strict sign $(-1)^j$. These follow by substituting the vanishing sine or the vanishing row in the determinant and dividing by the common negative argument. For cutoff 13 and lower sizes 251 through 259, the checked entrance load implies $S\ge5/13$ and $n\ge19k$. The earlier checked exterior data and the 239 signed archived intervals supply the preceding ranks. This proof supplies their high-angle determinant and the signed singleton for each eligible cell. [Literal signed-cell criterion](../lean/angular-interlacing/mixed-windows.md) · [Cutoff-13 signs and placements](../lean/angular-interlacing/cutoff13-windows-verification.md)

## Lean verification

Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474` checked proof commit `4b18ecf287389c023c6cb4893e9920c41e4bf251`. The hosted run compiled 147 repository modules, replayed all eleven new modules with the bundled Lean kernel, and audited 27 declarations. The original determinant, generic actual-cell transfer, and signed high-angle window each use only `propext`, `Classical.choice`, and `Quot.sound`. The raw report has SHA-256 `6dab185bd3914b3ee215b3ff42109cfd2d08f1f8c3e96aa56c8a0f144d0ee293`. [Original determinant](../lean/paired-profile/HighAngleOriginalDeterminant.lean) · [Generic cell transfer](../lean/angular-interlacing/OriginalDeterminantPhaseWindow.lean) · [High-angle cells](../lean/angular-interlacing/HighAnglePhaseWindow.lean) · [Hosted verification](https://github.com/ProgramComputer/open-math-research/actions/runs/46984635062) · [Report artifact](https://github.com/ProgramComputer/open-math-research/actions/runs/46984635062/artifacts/15662072251)

```sh
folder=topics/long-cycle-excedances/lean/angular-interlacing
python3 -Bu "$folder/check-high-angle.py" --plan
python3 -Bu "$folder/check-high-angle.py" /tmp/omr-high-angle
```

## Independent review

An agent-assisted reviewer checked the written cost argument against the finite determinant split, the original probability bounds and the literal original-row limit. The reviewer independently recovered the rational reserve $71297/912000$. The same reviewer checked the formal scope at `4b18ecf`. Both normalized rows use the same cutoff at sizes $n$ and $n+1$, and both use the lower-size phase $j\pi/n$. The two normalization factors are positive. Division by the negative argument preserves the old zero and yields the required successor quotient sign $(-1)^j$. The stated angular load and cell hypotheses apply to the closed interval, including its right endpoint. The review covers the determinant and original signed window in one cell. [Review record](https://github.com/ProgramComputer/open-math-research/pull/411)
