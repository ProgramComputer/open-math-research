# Reader report on sample-free matching with reusable resources

Fresh agent-assisted review, 22 December 2026. I read [the manuscript at 2148c7e](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/reusable-matching/paper.tex) independently of the formal sources and earlier reviews. This assessment covers the argument and exposition in the manuscript.

**Finding.** The proof gives a strictly positive uniform improvement over one half against the occupancy relaxation. The benchmark can use realized durations of its past choices. The analysis only truncates durations for the proposed priority rule, preserving its decisions within the horizon.

I checked the conditional residual scan using the recurrence for cumulative starts. Fixing the other duration rows makes the predecessor mask independent of the remaining row. The common worst rank in the threshold lemma preserves every relevant prefix, including ties. Promotion and the positive-rank comparison use both strict tests on selected predecessors. In the second scan the selected masses have already been averaged, so the new row is bounded by the feasible mean assignment row. The final numerical contradiction follows even with zero individual resource weights.

**Readability.** The proof outline explains why two scans are needed, and the last section states the limits of the small improvement. The distinction between a nonanticipatory benchmark and an adversary responding to private ranks is clear. I found no required mathematical correction.

## Editorial follow-up, 22 December 2026

The reader raised no substantive objection. The revision supplies a matching PDF, a dated source record and reproduction instructions.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
