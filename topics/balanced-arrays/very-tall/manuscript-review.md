# Independent manuscript review of the very tall array theorem

22 December 2026. Agent-assisted reading of the README, manuscript and all five inputs at `2148c7e6` without previous reviews or formal proofs.

## Finding

I found no substantive gap in the stated partial theorem. The counting model agrees with [Per Alexandersson’s formulation](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays). The quantifiers in the paper and README agree. One absolute constant suffices for $n\ge Cd^4\log(d+1)$, all $d\ge2$ and all $1\le r\le d$. The threshold is existential.

## Mathematical checks

- Negating the uniform assertion gives a sequence with $n/(d^4\log(d+1))\to\infty$. Bounded dimensions involve finitely many caps. The cited unrestricted result covers $r=d$. For proper caps the size bias comparison and the two survival bounds give $V\le C\sqrt d\min(\mu,h)$. This suffices to locate the first phase crossings without assuming global monotonicity.
- At $k/d\to c\in(0,\infty)$ the chance of a collision in the independent-column experiment is at most $\binom d2 k^2/n=o(1)$. At upper quotas, a total deficit $e=O(d^2)$ forces at least $n-e$ rows of size $r$. The fixed-size pair comparison gives the required exterior suppression. The profile determinant costs $O(d^3/n)$ in the logarithm even if $d-r=1$. The scalar comparison includes the neighboring saturated coefficient at $e=d$.
- The interior calculation uses the fixed positive deficit alternative. The stronger height assumption for a shrinking deficit is unnecessary there. Fixing $h_0$ first makes the three ranges meet. The errors $O(d^2/\sqrt n)$ and $\exp(O(d\log n)-cn/d^3)$ vanish after the constant is chosen sufficiently large. Near saturation the sum over odd phases has no extra factor $d$, which matters when $nh/d^2$ grows slowly.
- Both transition gaps tend to one on the logarithmic scale. The positive Gaussian alternating sum and the two principal phase signs give the full degree count.

## Exposition and limits

State $k/d\to c\in(0,\infty)$ explicitly in the lower coefficient subsection. Remove the private-note line from the upper saddle appendix. Explain the three ranges before introducing the angular estimates. Cite the bounded-dimension use of the fixed-cap theorem, add a date, credit AI assistance and give a bibliography alongside the ProgramComputer byline.

The [later uniform theorem](../eventual-all/README.md) removes the aspect restriction for sufficiently large $n$. Describe the quartic bound as an earlier step. I took the cited orientation and full-cap results as inputs. This review covers the written argument and makes no Lean or Rocq verification claim.

## Editorial follow-up, 22 December 2026

The proof now cites the fixed-cap theorem for bounded dimensions. The outline explains the three mean ranges and the lower-quota comparison assumes a finite, strictly positive limit for the scaled quota. The upper saddle appendix drops the private heading. The introduction puts the quartic bound in the context of the later uniform theorem.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
