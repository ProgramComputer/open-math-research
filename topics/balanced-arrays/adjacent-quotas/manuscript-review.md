# Independent manuscript reading

On 22 December 2026 a fresh agent read `paper.tex` and the topic README at `2148c7e6` without consulting previous reviews or a formal proof.

The definition agrees with the [SymCat balanced-array conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays). The manuscript obtains simple negative roots for $n\ge10^{200}$ and $200d\ge59n$ at every integer cap $1\le r\le d$. This is a partial theorem. The displayed degree and the cases of degree zero and one agree with the construction.

I checked the reduction from coefficient curvature to signs at increasing geometric nodes, the deficit normalization and the space needed for three neighboring terms on either side. I checked the Gaussian determinant, covariance, cubic and quartic moment estimates, torus and Taylor errors, the common Gaussian coupling, and the passage from regular profiles to both marginal expectations. I also checked the local limit argument, variance comparison and translation of the entropy integral. For example, the two retained second and third term pairs give a coefficient of at least $2(1-0.56/3.2^2)/1.001>1.88$. The sign bound is already positive at $3.2$. I found no substantive error in these steps.

In a follow-up check I compared the [orientation proof](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/orientation-normalization.md) with [Kahn and Neiman, Section 4, Lemma 8, p. 9](https://arxiv.org/pdf/1001.0610v1#page=9). I checked the paired-column multiplicity, the swapped bounds within one coordinate, the two auxiliary rows for distinct coordinates and the product along the diagonal. The hypotheses hold for this common row cap. Give a pinned reference and state the normalization explicitly.

In the conditioning paragraph, explain the two sign changes of the difference between the capped and uncapped laws of equal mean. For the lower bound on the conditioning probability, apply Jensen to the interpolated log mass at the integer mean and use the entropy bound on $nd+1$ sites. Point directly to the fixed-profile calculation in Section 2 and explain how the next two sections supply the slope and curvature estimates. State the original all-parameter question before the restricted theorem. Add dated references, contributor credits and build instructions.

This was an agent-assisted mathematical and exposition review of the source. Numerical spot checks were independent of the supplied script. I did not inspect the rendered PDF, check every external citation or perform Lean or Rocq verification.

## Editorial follow-up, 22 December 2026

The introduction now gives the original question, cites the orientation theorem and explains how Sections 2–4 fit together. The conditioning step gives the secant argument and the entropy estimate. The scalar-constant checker passed.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1080/01621459.1963.10500830
