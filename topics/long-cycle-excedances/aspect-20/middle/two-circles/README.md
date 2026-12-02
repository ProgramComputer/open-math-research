# Two explicit radii for the aspect-twenty contour

Let $k\ge8$, $r^2=s^2+\pi^2$ with $r>0$, and let $p_l=s+(2l+1)\pi i$ for $l\in\mathbb Z$. There is a radius $R$ satisfying

$$
(1+14/(5k))r\le R\le(1+3/k)r,\qquad
|w-p_l|\ge\min\{3r/(100k),\pi^2/r\}\quad (|w|=R,\ l\in\mathbb Z).
$$

The radius can be selected from two explicit candidates at every height. This replaces the widest-interval selection in the existing proof of the intermediate Fourier boundary estimate. [Earlier contour argument](../README.md) · [Formal statement](IntermediateTwoCircles.lean)

## The squared-radius gap

Put $t=3+9/(2k)$, $K=k/t$, $u=K(\pi/r)^2$, and $x=\max(100,1/u)$. Thus $xu\ge1$. Apply the proved two-candidate gap at the real parameters $x,K$ and the original height $s$. For $c=\min(1/25,4u)$ it gives a shift $a\in\{2-2c,2\}$ and $R^2=r^2(1+a/K)$ with

$$
\bigl|R^2-|p_l|^2\bigr|\ge c r^2/K
$$

for every signed odd pole. The identity $4/x=\min(1/25,4u)$ follows directly from the definition of $x$. The projected pole spacing depends only on $u$, so the auxiliary positive real $K$ is admissible. [Supplying real-parameter theorem](../../../lean/fourier-circle/FourierCircleChoice.lean)

Since $48/25\le a\le2$, the upper endpoint of the squared radius is $(1+3/k)^2r^2$. The lower endpoint is at least $(1+14/(5k))^2r^2$ by expanding both squares. Write $d=\min(3r/(100k),\pi^2/r)$. Then $R\le3r/2$, $d\le r$, and

$$
d(2R+d)\le 4rd\le \min\{r^2/(25K),4\pi^2\}=cr^2/K.
$$

If $|w-p_l|<d$ and $|w|=R$, then $|R-|p_l||<d$ and $R+|p_l|<2R+d$. Their product contradicts the squared-radius gap.

## Boundary estimate

On an old row $1000\le n\lt 10000$ with $8\le k$ and $20k\le n$, assume $n(\pi/r)^2\ge1$. When the first nonprincipal radius exceeds $(1+4/k)r$, use the outer radius $(1+3/k)r$ with pole distance at least $r/k$. Else use the two-candidate choice above. After capping its pole distance at $1/2$, the prefactor in the existing estimate of the circle error divided by $S=\pi/r$ is at most

$$
\max\{4r^2/\pi,(200/3)kr/\pi,2r^3/\pi^3\}.
$$

The program reuses the proven numerator majorants and their outward-rounded evaluations. It checks 57 cutoff groups covering $8\le k\le499$ and 630 height intervals covering $0\le s\le315$. All 35,910 bounds on the circle error divided by $S$ are strictly below $1/100$. It used the isolated radius in 3,170 boxes and the two-candidate bound in 32,740. Every pass is decided by an Arb interval comparison. The decimal maxima in the output are diagnostics. [Checker](check.py) · [Recorded run](output.txt) · [Underlying numerator bounds](../amplitude-review/review.md)

Run the checker from the repository root with python-flint installed. Lean 4.33.1 compiled both radius lemmas and audited their axioms. The numerical inequalities have an Arb replay. The normalized coefficient comparison and trace bound also compiled on the research pin. The two estimates below now bound the original cutoff logarithm on real-height intervals. The scalar certificate selects the applicable bound at each degree. [Coefficient and trace comparison](IntermediateCircleNumerator.lean)

```sh
python -I -B topics/long-cycle-excedances/aspect-20/middle/two-circles/check.py
```

## Coefficient estimates in Lean

The lattice estimate keeps the first sixteen pairs of odd poles. It bounds the remaining sum by a telescoping series, uniformly on a height interval. The frequency estimate uses the expansion of the original cutoff logarithm at positive height. Once the successive positive terms have ratio at most $e^{-u/2}$ for the interval's lower endpoint $u$, the first omitted term bounds the entire tail after division by $1-e^{-u/2}$. These estimates supply the two alternatives used in the scalar ledger. [Lattice estimate](IntermediateLatticeBound.lean) · [Positive-frequency estimate](IntermediateFrequencyBound.lean) · [Tail comparison](IntermediatePoissonTail.lean)

The following driver uses the same pinned toolchain and checks the new modules with warnings treated as errors. It also runs the bundled Lean kernel checker and audits the reported axioms.

```sh
python3 -B topics/long-cycle-excedances/aspect-20/middle/two-circles/check-analytic.py --plan
python3 -Bu topics/long-cycle-excedances/aspect-20/middle/two-circles/check-analytic.py /tmp/long-cycle-two-circles
```

At `6c8b8dd1263b8b40829e3527c3045256099aac89`, Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and mathlib `0df444a360eaa60ab8c11dca51a86af692955474` compiled 19 repository modules. The bundled kernel checker replayed all nine new modules, and 15 endpoint declarations passed their axiom audit. Reconstructing the build inputs independently reproduced all 19 staged digests. The original positive-frequency theorem is `RepositoryQuotientAudit.original_cutoff_frequency_box`. Its axioms are `propext`, `Classical.choice` and `Quot.sound`. The raw report's SHA-256 is `c867418e111faa58439f3c93a41ee53c36e09f3837a8ee13e1de049510f0783a`. [Pinned build](https://github.com/ProgramComputer/open-math-research/actions/runs/46962950135) · [Verification report](https://github.com/ProgramComputer/open-math-research/actions/runs/46962950135/artifacts/15650845318)

## Original consecutive rows

[`original_intermediate_aspect20_interlacing`](OriginalIntermediateTwoCircleInterlacing.lean)
proves strict interlacing of the original quotient rows and weak interlacing
of the original rows in Lean 4.33.1 for $1000\le n\lt 10000$, $8\le k$, and $20k\le n$.
The two-circle scalar and coefficient bounds give $W|f(x)|\le S/100$ for
the original trace $f$ on one circle. The normalization cancels the original
numerator at the principal pole. [Pointwise verification](verification-pointwise.md)
The [boundary and root transfer](../centered/README.md)
uses that circle for both adjacent sizes. [Full verification record for this range](verification.md)

The proposed [lower-size extension](lower-sizes.md) gives the statement,
four-fifths seam argument and exact arithmetic checks for $251\le n\lt 1000$.

Rebuild the original analytic dependencies, regenerate all ledger modules,
and replay the endpoint on the common research pin.

```sh
python3 -B topics/long-cycle-excedances/aspect-20/middle/two-circles/check-original.py --plan
python3 -Bu topics/long-cycle-excedances/aspect-20/middle/two-circles/check-original.py /tmp/lean-original-intermediate
```
