# Reader report on the planar KT communication lower bound

Fresh agent-assisted review, 22 December 2026. I read [the manuscript at 2148c7e](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/kt-communication/paper.tex) independently of the formal sources and earlier reviews. This assessment covers the argument and exposition in the manuscript.

**Finding.** The finite lower bound and its consequences for prescribed schedules follow. I checked the gamma recurrence, the real shift estimate, and the strict branch choice at each loss's own node. The perturbation creates a payment on cross-evaluation. The reversal collects the remaining potential up to the stated quadratic error even with arbitrary later mixing. The extra hindsight round cancels the residual gradient at zero.

The communication sum uses the same prescribed schedule across different loss sequences. The text correctly limits the conclusion for adaptive or randomized schedules to runs satisfying the single-round cap. The distinction between the coarse and sharper estimates is clear.

**Scope correction.** The sentence in the scope paragraph calling the scalar fixed-network question open has been overtaken by the [companion scalar manuscript](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/fixed-network-kt/paper.tex). Cite its sufficient constant budget for a given mixing matrix. Keep the undetermined optimal coefficient of the planar bound separate. This correction leaves the planar theorem intact.

## Editorial follow-up, 22 December 2026

The revision distinguishes two-dimensional predictions from the subsequent scalar result for a fixed matrix. The latter now has a direct citation.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
