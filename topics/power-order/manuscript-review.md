# Reader report on universal order under power completion costs

Fresh agent-assisted review, 22 December 2026. I read [the manuscript at 2148c7e](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/power-order/paper.tex) independently of the formal sources and earlier reviews. This assessment covers the argument and exposition in the manuscript.

**Finding.** The strict local and global conditions are equivalent as stated. The extra comparison at a single start time is confined to the longer-first concave case. I checked the auxiliary job forcing a prescribed start, the monotonicity of the power increment ratio and the averaging weights for the intervening jobs.

For the key secant argument I checked that clearing the two derivative bounds yields the same polynomial expression in the ratio and its power. The moving intervals remain nondegenerate even at initial time zero because the intervening block is nonempty. For convex costs the prefix induction uses the ratio only on nonempty prefixes, so it avoids evaluating it at zero. The shorter-job case also handles a zero weight without division by zero.

**Readability.** The separation into three cases makes the use of local strictness easy to track. The tie example correctly explains why a weak endpoint would be insufficient. I found no required correction.

## Editorial follow-up, 22 December 2026

The reader raised no substantive objection. The revision supplies a matching PDF, a dated source record and reproduction instructions.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1007/s10951-015-0466-5
- https://doi.org/10.1137/1.9781611973198.10
