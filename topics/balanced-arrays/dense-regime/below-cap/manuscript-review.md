# Independent manuscript review of simple negative zeros below the cap

Agent-assisted review, 22 December 2026. I read the [manuscript](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/paper.tex) and [topic README](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/README.md) at commit `2148c7e6` independently of earlier reports and formal proofs.

**Verdict.** I found no substantive gap in the uniform estimate or in the same-index localization. The hypotheses in the README agree with the written proof. The claim about individual disks assumes $D\gt d/2$ and $\alpha\le1/2$. The loss estimate itself holds throughout $2\le d\le n$ for all caps.

## Proof checks

The conditional model chooses each column independently at a fixed quota. Its probability of respecting the cap is the ratio of the capped and unrestricted counts in [Alexandersson’s model](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays). The disk comparison uses indices $i\le(1-\alpha)D$.

The Legendre substitution gives the potential $n(n+1)/(4\cosh^2(y/2))$. Integrating between zeros yields the stated logarithmic spacing. The factors in each Schur–Szegő composition have equal degree and negative roots. [Katkova, Shapiro and Vishnyakova, Theorems 4 and 6](https://doi.org/10.1016/j.crma.2010.11.031) therefore preserve reality and the mesh bound. The single centered factor costs at most $h+\log 3$ in the negative logarithm. The remaining close and far factors are controlled by the tilted variance.

The block estimate about a mode gives $\mathbb E(K-m)^2=O(1+m/d)$. Combining it with the Bernoulli mean-index bound gives $m=O(i+1)$ once $d$ is large. This avoids a loss at small caps. Substituting $s=\alpha D$ into the row tail exponent gives $ds^2/(nD)=A^2(D/d)\log(n+1)$. Since $D/d\gt 1/2$, one absolute choice of $A$ absorbs both the row union bound and the centered factor. Rouché comparison on the separate midpoint circles excludes additional capped zeros of smaller modulus. The [orientation estimate](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/orientation-normalization.md) handles $D\le d/2$ and $d\gt n$ directly.

I replayed the [finite example](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/example/verify.py) with its pinned input. All six capped and seven unrestricted brackets passed. Exactly indices 1 through 3 met the separate tolerance $1/49$.

## Exposition and limits

Define $a_k$ directly before the theorem. State the disk hypotheses in the README and explain that the example has $d\gt n$ and illustrates a different tolerance. Give a bibliography with a pinned orientation reference. The [uniform eventual theorem](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/eventual-all/README.md) supersedes the asymptotic claim about root types. The relative location of individual roots remains useful. This review concerns the written argument and example only. It supplies no formal verification or interlacing claim.

## Editorial follow-up, 22 December 2026

Defined the coefficients and stated all disk hypotheses separately from the loss bound. Explained the clipped row counts in the exact example, why it lies outside the disk theorem and why its tolerance differs. Cited the orientation and mesh inputs and distinguished localization from the subsequent eventual theorem.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1080/01621459.1963.10500830
