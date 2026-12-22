# Independent manuscript review of the critical-aspect theorem

22 December 2026. Agent-assisted mathematical and expository reading of the README, paper and four inputs at `2148c7e6`. I used neither earlier verdicts nor a formal proof.

## Finding

The proof supports the stated partial theorem and its logarithmic-cap corollary. For every fixed $\alpha_0>0$, the threshold depends on $\alpha_0$ and works for all $n\ge\alpha_0d^2$ above it, all $d\ge2$ and all $1\le r\le d$. The common column sums and row cap are those of [Per Alexandersson’s original conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays).

## Mathematical checks

- The preceding quadratic result reduces failure to a compact interval of positive aspect ratios and $r>c_*\log n$. In the lower window, truncation of a bounded-mean binomial has superpolynomially small cost. Weighting by $S(d-S)$ shifts its unrestricted mean by $1-2p$, which explains the half-step offset in the phase.
- In the middle, $da\to\infty$ follows from divergence of both $\mu$ and $d-\mu$. The fourth cumulant leaves a coefficient of order $a/d$ on $Q_2^2$ by the fixed-size factorial identity and the Lipschitz variance estimate. The inequality $Q_2^2\le dQ_4$ then suffices. With $n\asymp d^2$ the fifth-order integrated error is $O(d^{-1/2})$. Using the coarser quartic estimate for exponential domination costs a bounded factor. I checked the separate bounded-variance and near-saturation phase sums.
- At fixed corank $c$, complementation converts the cap to a lower bound of $c$ holes. The forward switching preserves it. The switching bound controls actual arrays, while the separate conditioned tail controls the candidate profiles. The cutoff $\lceil\log d\rceil$ meets [Greenhill, McKay and Wang, Corollary 5.2](https://web.maths.unsw.edu.au/~csg/papers/irregular-final.pdf#page=33). At positive scaled distance the phase shift $V/(2m)$ cancels the change due to the factor $-d/(2\ell)$ in the log radius. At zero scaled distance the deficit curvature diverges, including the deterministic neighbor.
- The two joins have positive limiting log gaps. For each $M>0$, choosing $\alpha_0<1/(B^2M)$ places the remaining dimensions in the rank-dependent theorem for all sufficiently large $n$.

## Exposition and limits

The cited [scalar comparison](../very-tall/very-tall-upper-quota.md) displays the weaker lower bound $d^2(n-1)/((e+d)(n+e+d))$. It already diverges here. Alternatively, retain the stronger logarithmic bound and explain that each interval of integration has length $d$ and right endpoint at most $e+d$. Reintroduce the angular notation locally and emphasize the first crossing in LaTeX. Add a date, AI disclosure and bibliography alongside the ProgramComputer credit.

The [later uniform result](../eventual-all/README.md) rules out the infinite sequences discussed in the original text. Date that discussion. I treated the earlier orientation, quadratic, full-cap and rank-dependent theorems as cited inputs. This report assesses the written proof only.

## Editorial follow-up, 22 December 2026

The angular appendix now defines its probability law, characteristic functions and integration charts locally. The proof explains why first crossings are ordered. At small deficit it uses the lower bound actually displayed in the cited scalar proof, which diverges in this range. The restrictions on infinite sequences are dated and followed by the later uniform theorem.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
