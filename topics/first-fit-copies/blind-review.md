# Independent review of repeated First Fit

Agent-assisted blind review, 29 December 2026. I read the anonymized manuscript and short argument, checked the primary sources and wrote an independent implementation before inspecting the supplied checker. I recorded the following mathematical judgment before opening the Lean files.

## Judgment

**Pass.** The argument disproves the exact conjecture for $k>1$. Already at $k=2$ the absolute ratio is at least $17/12>11/8$. For fixed $k=2$ the family proves the same lower bound asymptotically. No mathematical gap found. Neither the sharp ratio nor the behavior at each fixed $k\ge3$ is required to refute the conjecture. The example leaves the separate proved upper bound in Theorem 2 of the source intact.

## Statement and provenance

I checked Baghel, Ravsky and Segal-Halevi, [SAGT 2024, pp. 483–500](https://doi.org/10.1007/978-3-031-71033-9_27), in the [conference proceedings](https://www.cwi.nl/documents/199841/proceedings.pdf). Sections 1.2, 3.2 and 5.1 specify the least eligible bin, $D_k$ as repeated whole lists, and the item constraint. In particular, §3.2 explicitly permits two different items with the same size in one bin. The conjecture appears under the lower-bound heading following Theorem 2 in §5.1 on printed p. 491. Its equality claim entails the proposed upper bound on every $k=2$ instance. The algorithm in §5.2 sorts first and is outside this conclusion.

I also checked the two-author [2023 preprint, §4.1, p. 8](https://arxiv.org/pdf/2311.16742v1#page=8), the three-author [2025 version, §§1.1–1.2](https://arxiv.org/pdf/2311.16742v3#page=2), and the [2026 extended paper, §5.1, p. 15](https://arxiv.org/pdf/2605.12812v1#page=15). The dates, authors, titles, versions and the published chapter citation agree. The [2023 numerical tests, §7.2](https://arxiv.org/pdf/2311.16742v1#page=15) already accompany the earlier example. Credit both to the two-author preprint before discussing the [2026 experiments, §8.1](https://arxiv.org/pdf/2605.12812v1#page=28). The draft's word “later” could suggest that the evidence originated after the conference publication.

## Reconstruction

Take $m=6r$ items per class and label them by position in the original list. All sizes lie in $[1,83]$. Repeat those same positions in the same order. The total load is $2m(12+28+41+42+43)=83\cdot4m$. Within each pass the items of any one index across the five classes split into the two full bins $41+42$ and $12+28+43$. Separate bins for each index and pass establish feasibility with $4m$ bins. Capacity gives the matching lower bound.

The first pass creates successive blocks of $m/6,m/2,m/2,m,m$ bins with spaces $11,27,1,41,40$. Each block receives the maximum possible number of items of its size. Earlier blocks have too little room for an item of the next size. The second pass puts precisely $m$ items of size $12$ into the $m/2$ bins with space $27$, leaving $3$. It then puts one $28$ in each of the $m$ earlier singletons of size $42$. Those bins now have space $13$. The equal-size items paired in the same pass have distinct positions. Every second-pass placement in a first-pass bin adds a size absent there in pass one, so the identity rule never obstructs these first choices. The maximum residual space is now $40$. The remaining sizes $41,42,43$ open $m/2,m,m$ new bins in order. Thus the count is $19r+15r=34r$, exceeding $11(24r)/8$ by $r$. This unbounded excess rules out every fixed additive allowance at that slope. The connection-time ratio in the equal-slot model with two occurrences is $(2/(34r))/(2/(24r))=12/17$.

Run `python3 independent.py` with Python 3 and assertions enabled. My script computes loads from item positions, checks both ordered bin tables and searches for a full two-bin partition of one of each size. It also checks the multiplicity and distinctness of every identity. It passed for every $r$ from 1 through 12, the published §5.1 example and a separate identity test where capacity alone would allow an illegal repetition. The supplied `verify.py` also passed for $r=1,2,3,7,12$. These finite tests supplement the unrestricted argument.

## Readability

The equal-slot motivation, the two complementary full bins, the one-unit difference between the singleton residual capacities, and the explanation of the factor six make the construction reproducible. The two numbered lemmas separate optimality from the algorithm trace. The table is a useful worked description in opening order. I inspected all three rendered review pages. The equations, table, references and labels were legible. I found no hidden dependence on code or on prior familiarity with the method.

Two small wording improvements would help. In the abstract, say the second pass *uses* the bins needed later, since they still have $13$ units free. In the overview, identify the two relevant bins as the $42$ and $43$ singletons and the medium and larger items as $28$ and $41$. This prevents a reader from interpreting the two types as an exhaustive list of all first-pass bins. Restore the byline, date, credits and AI disclosure after blind review.

## Follow-up after reading the Lean sources

The formal statement in `RepeatClaim.lean` is adequate for the full disproof. `Repeated.firstFit` folds over $k$ concatenated lists of the original indices. `place` visits bins in opening order, rejects a repeated index or insufficient capacity, and opens a new bin only after the last rejection. Prepending inside a bin changes neither its load nor identity membership. `feasible` requires in-range indices, no duplicate per bin, sufficient capacity and exactly $k$ occurrences per index. The out-of-range default size cannot affect this input or its certified comparison. Empty lists allowed by the validity predicate and empty comparator bins cannot produce the asserted violation. The actual witness has 30 positive items, and the comparator has 24 nonempty bins.

`Repeated.Claim` negates the upper bound against all feasible comparators for natural sizes. Every such valid nonempty instance is an allowed original instance. A universal upper bound against the optimum would also hold against each feasible comparator. In `Resolution.lean`, `Repeated.resolution` instantiates this implication at $k=2$, capacity $83$ and the five six-item blocks. The triples use offsets $0,6,24$ and the pairs use $12,18$. Duplicating these bins keeps the two occurrences separate. The proof uses `legal`, `offline`, `online` and the comparator length to obtain the impossible inequality $272\le264$. This covers the conjecture's disproof from the definitions without needing an optimum lower bound.

The supplied formal sources do not assert exact optimality, the family for arbitrary $r$, the asymptotic lower bound, or the electricity interpretation. Those conclusions are on paper. This follow-up compares source statements and definitions only. I did not run Lean, audit axiom output or replay a kernel export.

## Changes after review

The final manuscript identifies the 2023 example and numerical tests, names both size classes in the overview and says the second pass uses the earlier bins. It restores the byline and credits. The DOI resolver returned HTTP 503 during the link check. The PDF links the displayed DOI to its Crossref record. The topic README links the publisher DOI directly.
