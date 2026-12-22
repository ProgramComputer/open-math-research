# Independent manuscript review of the marked-row sign test

Agent-assisted review, 22 December 2026. I read the [manuscript](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/finite-aspect/marked-row/paper.tex) and [topic README](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/finite-aspect/marked-row/README.md) at commit `2148c7e6` independently of earlier reports and formal proofs.

**Verdict.** The finite sign criterion, its sharper seven-term variant and the asymptotic variation argument are sound for the stated proper caps. The manuscript proves the initial 505,661-root interval in the example. The README also reports results of subsequent arguments. The full range in [Alexandersson’s question](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays) extends beyond this test.

## Proof checks

Double counting insertions and deletions gives the normalized extension probability $1-e$. At a balanced profile, column symmetry gives the factor $(1-r/d)/(1-K/N)$. The [mixed orientation inequality](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/orientation-normalization.md#extension-across-two-coordinates) applies to two distinct reduced columns in the residual array. It yields log-concavity of $F_j$. The orientation input is [Kahn and Neiman, Lemma 8](https://arxiv.org/pdf/1001.0610#page=9). Equal means exclude a larger top mass by the single sign change that such an excess would force. The residual extension odds give the stated monotone recursion with positive denominators.

The four decrements have range at most $L$. At distance two the sum of the two log corrections is at least $-L-(D_1-D_0)$. The arithmetic–geometric mean inequality then gives the even contribution used in the proof. The lower polynomial decreases for $0\le u\le1$. The uniform error $729/n$ suffices at the smallest allowed height. The strict quotient bound exceeds $9/4$, as required by the [geometric disk theorem](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/root-distributions/single-sign/paper.tex). For the asymptotic argument the two paths change the headroom by $O(\log n)$, negligible compared with $\sqrt d$. The derivative bound tends to zero as $z$ grows. The weighted sum of the path errors is $O(\eta/n)$, which survives multiplication by $d$ with vanishing error.

I ran the pinned [checker](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/finite-aspect/marked-row/verify.py) on its [rational witnesses](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/finite-aspect/marked-row/quota-blocks.json), loading its two helper modules from the same commit. The 270 interval tests and 51 single-quota tests covered 504,159 through 505,661 without gaps. Adding the 95 outer roots gives 505,756.

## Exposition and limits

Introduce the original question explicitly and state $1\le r\lt d$ in the README test. Define the probability measure on feasible arrays and distinguish the four decrements from the five quotas they involve. Replace pull-request references with pinned proofs. The abstract should specify that 2,244 is the remainder for these tests. [Mixed phases](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/finite-aspect/marked-row/mixed-phase/README.md) add 809 and the [complete instance](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/balanced-arrays/dense-regime/below-cap/finite-aspect/marked-row/complete-instance/README.md) covers the last 1,435. I checked the scope of those follow-ups only. This review gives no Lean or Rocq coverage.

## Editorial follow-up, 22 December 2026

Specified the uniform capped-array law, the proper-cap condition and the four decrements on five quotas. Replaced pull-request citations with pinned proofs and linked the witnesses and replay. Separated the paper’s 505,661 inner roots and 95 outer roots from the subsequent 809 and 1,435.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1002/rsa.20395
