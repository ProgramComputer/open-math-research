# Independent manuscript review of row deficits and outer roots

Agent-assisted review, 22 December 2026. I read the [manuscript](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/finite-aspect/upper-edge/paper.tex) and [topic README](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/finite-aspect/upper-edge/README.md) at commit `2148c7e6` independently of earlier reports and formal proofs.

**Verdict.** The switching argument proves the finite test and the stated uniform lower bound on the number of simple negative outer roots. The array count agrees with [Alexandersson’s definition](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays). The general all-size question remains outside this result.

## Proof checks

Fixing all other rows makes the transfer a ratio of two binomial counts. Every assignment feasible after the transfer was feasible before it. The generating polynomials for holes are multiaffine in the markers. The [Rayleigh criterion of Borcea, Brändén and Liggett, Theorem 4.1](https://arxiv.org/pdf/0707.2340#page=21) applies after coefficient extraction. Regular columns make the conditional law independent of which larger-row support was fixed. This last symmetry is needed to deduce $\mathrm{Var}(Y)\le\mathbb E Y$ unconditionally. Cauchy–Schwarz then gives the claimed lower ratio with denominator $m+b-a+2$.

The distinguished row restores regularity only after allowing all choices of the higher columns. The factor $\binom d\ell$ cancels in the comparison. Summing the step costs gives $j(t+1-j)=uv+\min(u,v)$. The zero loss at an endpoint justifies the second bound in $\delta(s)$. I checked the exchangeability identity for the expected number of active rows and the low-column correction $\ell/d$. The unit term in $L(s+d)-L(s)$ covers that correction. As the quota increases, $X$ and $B$ decrease weakly while $H$ increases on the admissible range. The [log-concavity bound](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/orientation-normalization.md) controls the tails, so the disk counts and signs isolate the last $D-k$ roots.

The choice $j=\lfloor\epsilon d/(1+d^2/n)^{2/3}\rfloor$ gives the stated order even with a remainder in $nr/d$. For $n=d^2$ that remainder vanishes. The stronger finite criterion therefore permits $j=\lfloor d/16\rfloor$ for the indicated middle caps.

I replayed [the rational test](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/finite-aspect/upper-edge/verify.py) and [the profile enumeration](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/finite-aspect/upper-edge/verify-profiles.py) from the pinned sources. The last inner quota was 502,387 and the first outer index was 507,905. The enumeration checked 84 feasible cases and 72 positive extension identities.

## Exposition and limits

The README and abstract should describe 5,518 as the number this pair of tests leaves in the annulus. The [later proof](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/finite-aspect/marked-row/complete-instance/README.md) classifies all 508,000 roots. Add the Rayleigh theorem number and say explicitly why column permutations preserve the law of $Y$. The finite test retains value alongside the [ineffective eventual theorem](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/eventual-all/README.md). I did not recheck the later proof or perform Lean or Rocq verification.

## Editorial follow-up, 22 December 2026

Identified the precise Rayleigh criterion and explained why column permutations preserve the conditional count. The abstract, example and README now distinguish the 5,518-root remainder of the two tests from the later proof for every root of this instance.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1090/S0894-0347-08-00618-8
