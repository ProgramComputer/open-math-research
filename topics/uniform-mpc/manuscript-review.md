# Reader report on uniform noise gains in predictive output regulation

Fresh agent-assisted review, 22 December 2026. I read [the manuscript at 2148c7e](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/uniform-mpc/paper.tex) independently of the formal sources and earlier reviews. This assessment covers the argument and exposition in the manuscript.

**Finding.** The domain distinction is essential and stated accurately. I checked the common-input comparison, the geometric drop of the value plus storage, and the finite-prefix induction. Fixing the prefix before the two horizons ensures that the comparison constants survive arbitrary switching. Adding observer storage absorbs the estimation error. Nearest-point projection costs at most a factor of four in squared distance, conditional on the stated observer estimate.

For the unrestricted continuation, a single noise impulse forces the second applied control for every minimizing plan. The growing predicted signal offsets the decaying plant gap at each tail stage. The claimed quadratic lower bound follows at time two. The additional finite-gain estimate for each fixed horizon is consistent with this divergence.

**Readability and correction.** The separate fixed-horizon calculation prevents a vacuous interpretation of the lower bound. I found no mathematical gap. The reviewed title block omits the manuscript date. Please add a dated revision alongside the byline and retain the assistance disclosure.

## Editorial follow-up, 22 December 2026

The title block now includes the revision date and retains the assistance disclosure.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
