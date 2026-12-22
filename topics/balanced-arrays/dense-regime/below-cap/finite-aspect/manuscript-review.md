# Independent manuscript review of the finite bound at quarter dimension

Agent-assisted review, 22 December 2026. I read the [manuscript](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/finite-aspect/paper.tex) and [topic README](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/finite-aspect/README.md) at commit `2148c7e6` independently of earlier reports and formal proofs.

**Verdict.** The proof supports the stated bound at $n\ge10^6$ and $d\ge n/4$ for all caps. It also supports both exact disk counts in the million-row example. [Alexandersson’s conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays) asks for real-rootedness at every size. The finite estimate permits an interval of unclassified roots.

## Proof checks

The cyclic construction realizes every quota through $D=\lfloor nr/d\rfloor$. At a fixed unrestricted quota each row has the stated binomial law. A union bound over rows works without row independence. The half-step tilt cancels the linear term in the expansion of the seven central weights. The logarithmic error is at most $737/n$, small enough to allow the additional one percent cap loss.

For $a\ge1/2$ the cubic in $\cos\phi$ increases throughout $[-1,1]$. Its minimum at $-1$ increases with $a$. The lower bound after subtracting both errors is $0.032-2.51\cdot0.011-0.003=0.00139$. Thus the rotated image stays in an open half-plane. This proves both the winding count and the sign. At the ends the [orientation bound](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/orientation-normalization.md) gives a quotient above nine. The disk counts strictly order the two families of radii. A block of $b$ missing indices can cost $b+1$ roots, which explains the final rounding allowance.

I read and replayed [the rational checker](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/finite-aspect/verify.py) and replayed [the angular checks](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/finite-aspect/verify-angular.py) from the pinned sources with Python 3 and assertions enabled. The first gave 333,333 roots inside radius $2^{-250000}$ and 500,000 inside radius one, with neither boundary meeting a root. It also reproduced the lower bound of 501,926 simple negative roots. The second passed 27 checks.

## Exposition and limits

Name the binomial tail inequality and its hypotheses at the point of use. Explain that the second radius uses a separately enclosed tilt. Link the scripts beside the example. The angular-bracket extension mentioned in the README requires a separate argument. This review covers the manuscript and the reported replays only.

Label 501,926 as the guarantee of this method. The [later complete argument](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/finite-aspect/marked-row/complete-instance/README.md) accounts for all 508,000 roots of this instance. The [uniform eventual theorem](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/eventual-all/README.md) has an unspecified threshold. It supplies no numerical substitute for this calculation. No Lean or Rocq verification is claimed here.

## Editorial follow-up, 22 December 2026

Identified the independent bounded variables for Hoeffding’s estimate and distinguished the separate enclosure at tilt one half from the half-step formula. Linked both scripts and the separate angular proof. Labeled 501,926 as this bound’s guarantee and cited the complete 508,000-root proof.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1080/01621459.1963.10500830
