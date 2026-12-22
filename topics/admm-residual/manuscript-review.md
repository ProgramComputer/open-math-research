# Reader report on the sharp ADMM primal residual

Fresh agent-assisted review, 22 December 2026. I read [the manuscript at 2148c7e](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/admm-residual/paper.tex) independently of the formal sources and earlier reviews. This assessment covers the argument and exposition in the manuscript.

**Finding.** The last-iterate estimate follows under the stated attainment, curvature, penalty and horizon hypotheses. I derived the two support inequalities from the minimizations and checked the signs of both end-point comparisons. I also expanded the scalar polynomial identities for the potential difference, initial term, cancellation of objective values, second square completion and final remainder. They agree coefficient by coefficient. The same identities hold for vectors by bilinearity on their finite-dimensional span.

The initial square handles the negative first variation weight. The remaining weighted variations bound the accumulated deviation, including at the smallest allowed horizon of four. The equality example uses admissible kink subgradients even at the first update, where the second block still starts at zero.

**Readability.** The normalized variables make the long identities checkable. The paper distinguishes the equality example from the stated formal coverage of the bound. I found no required correction.

## Editorial follow-up, 22 December 2026

The reader raised no substantive objection. The revision supplies a matching PDF, a dated source record and reproduction instructions.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
