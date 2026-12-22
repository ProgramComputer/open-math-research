# Reader report on constant gossip for scalar KT

Fresh agent-assisted review, 22 December 2026. I read [the manuscript at 2148c7e](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/fixed-network-kt/paper.tex) independently of the formal sources and earlier reviews. This assessment covers the argument and exposition in the manuscript.

**Finding.** The proof establishes the centralized potential bound and uniform sublinearity for a fixed comparator, with a constant gossip budget chosen after the mixing matrix is given. I checked the spectral condition, the gamma ratio estimate by summing its increments, and the resulting bound on the change in the prediction. The chord defect argument includes the endpoint case where the average feedback has absolute value one.

Tracking every further power of the mixing matrix closes the induction. The decaying disagreement term is paid for by the defect when the regret sum telescopes. The last growth estimate for the potential is uniform outside the central interval. The quantifiers are consistent with the companion planar obstruction.

**Readability.** The proof separates transport from local perturbations effectively. The phrase “exact scalar averaging” in the closing paragraph could suggest that a finite matrix power must equal the averaging projection. I recommend “scalar predictions, exact arithmetic in the weighted mixing steps and all-pairs regret.” The proof needs only the stated entrywise approximation. I found no mathematical gap.

## Editorial follow-up, 22 December 2026

The scope paragraph now specifies exact arithmetic in the mixing steps. It does not require finite-time exact averaging.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
