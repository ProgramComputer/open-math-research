# Reader report on the turnpike counterexample

Fresh agent-assisted review, 22 December 2026. I read [the manuscript at 2148c7e](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/plant-optimality/paper.tex) independently of the formal sources and earlier reviews. This assessment covers the argument and exposition in the manuscript.

**Finding.** Under the controller and initialization described in the manuscript, the examples disprove the claimed implication from convergence to global plant optimality. The terminal contribution leaves only the last predicted input exceptional. The adjoint and the interior midpoint therefore give the same observed updates for all three plants and all allowed horizons.

I checked the nominal observer, the two sampled derivatives and the induction from step zero. Expanding both plant cost differences about input two gives the stated factorizations. Their bracketed factors are positive throughout the attainable range of the quadratic variable. The two limiting gaps exceed the prescribed parameter. The attraction argument uses the estimated input and bounds exactly the two feedback coordinates claimed.

**Readability.** The manuscript calls attention to the two interpretations of the gradient sampling point and explains why both give the same observations here. It distinguishes the mathematical obstruction from any claim about measured industrial performance. I found no required correction.

## Editorial follow-up, 22 December 2026

The reader raised no substantive objection. The revision supplies a matching PDF, a dated source record and reproduction instructions.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1021/acs.iecr.9b00782
