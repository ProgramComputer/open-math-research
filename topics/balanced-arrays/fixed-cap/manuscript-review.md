# Independent manuscript review of the fixed-cap theorem

22 December 2026. Agent-assisted mathematical and expository review of the README, paper and all six included sections at `2148c7e6`. I read these before consulting any previous assessment and used no formal proof.

## Finding

The argument supports the stated partial theorem on its cited inputs. For each fixed $r\ge1$ a single threshold $N_r$ works for every $d\ge\max(2,r)$. I checked the array definition against [Per Alexandersson’s conjecture](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays). The paper proves simplicity as well as real-rootedness in this range. It makes no consecutive interlacing claim. The cyclic assignment realizes every prescribed profile of the required total, including quota zero.

## Mathematical checks

- The rank-dependent bound at fixed $r$ leaves $d^2/n\to0$ on an unbounded dimension subsequence. This gives $D/d\to\infty$ for $D=\lfloor nr/d\rfloor$, so the two sets of endpoint indices separate.
- At $k/d\to c>0$, the maximum margin product divided by $(dk)^{2/3}$ is $O(d^{-1/3})$. The bounded normalized row variance and constant columns meet [Greenhill, McKay and Wang, Corollary 5.2, p. 33](https://web.maths.unsw.edu.au/~csg/papers/irregular-final.pdf#page=33). The conditioned factorial moment cancels the constant in the exponent. The binomial normalization contributes $d/(2k)$ to the logarithm of the test radius. This matches the phase shift at the lower endpoint.
- At the upper endpoint the projected period lattice has covolume $(2\pi)^{d-1}/\sqrt d$. The Gaussian term for the fixed profile therefore has the stated factor $\sqrt d$. The determinant comparison costs $O(e/M)=o(1)$, including saturation. The scalar curvature lower bound diverges for $d\le e=o(d^2)$.
- In the interior the off-axis bounds use both $n\mu/d^2\to\infty$ and $n(r-\mu)/d^2\to\infty$. Summation over the other odd phases preserves the small error. The constrained torus and the projected period lattice have different measure factors. Both are used consistently. At either change of test radius the logarithmic separation tends to one. The alternating signs exhaust the degree.

## Exposition and limits

Define $D$ before the first profile construction. Introduce the quota as the common column sum and explain why two different test radii are needed before the phase calculation. Remove the private-note heading in the localization appendix. Keep the ProgramComputer credit, add a date and AI disclosure, and identify the pinned input theorems in a bibliography.

The [later uniform theorem](../eventual-all/README.md) removes dependence on $r$. Present the restriction on infinite counterexample sequences as historical. The all-row question remains separate. I took the cited fixed-pair, unrestricted, orientation and rank-dependent results as inputs. I did not audit their proofs or check a Lean or Rocq development.

## Editorial follow-up, 22 December 2026

The introduction now defines the quota and degree before constructing profiles and explains how the two test radii overlap. The localization appendix drops the private heading. The bibliography identifies the fixed-pair, full-cap, rank-dependent and orientation results. The later uniform theorem supersedes the historical restriction on counterexample sequences.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
