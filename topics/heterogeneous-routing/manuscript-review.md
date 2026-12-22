# Reader report on worst demand splits on parallel links

Fresh agent-assisted review, 22 December 2026. I read [the manuscript at 2148c7e](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/heterogeneous-routing/paper.tex) independently of the formal sources and earlier reviews. This assessment covers the argument and exposition in the manuscript.

**Finding.** The paper proves the fixed-total comparison, uniqueness of maximizing aggregate loads and the full interval criterion for ties. I checked the one-sided marginal condition and its converse, the contradiction for two distinct load vectors at the same demands and the symmetric construction by continuous level selection.

For the comparison, a user sending flow to the dearer link supplies the price term once. Adding the remaining users' derivative contributions gives the reverse ordering of social marginals. Conservation and strict excess over the cost tangent then force different loads to have lower cost. For ties, the common weak order of individual marginals makes equality of their averages sufficient for user-by-user equality. The resulting row formula works even for zero demands. I recomputed the endpoint example and its cost.

**Readability.** Separating the cost comparison from the classification avoids assuming identical supports. The scope statement correctly fixes total demand when discussing the inefficiency ratio. I found no required correction.

## Editorial follow-up, 22 December 2026

The reader raised no substantive objection. The revision supplies a matching PDF, a dated source record and reproduction instructions.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1007/978-3-642-13036-6_24
- https://doi.org/10.1007/s00224-012-9421-4
- https://doi.org/10.1007/s10479-014-1747-7
