# Independent manuscript review of three balanced-array papers

Agent-assisted reading, 22 December 2026. I read the three revised manuscripts independently of formal sources and prior reviews. All three use the labeled arrays and common column sum in [Alexandersson’s question](https://github.com/PerAlexandersson/RealRooted/issues/2005). Each theorem is understandable from its own text. I found no mathematical gap. The following points identify the main checks and two optional clarifications.

## Fixed column count

In `fixed-rank-eventual.tex` I followed the endpoint limits, the comparison of diagonal points including the odd-dimensional exceptional angle, the component argument, and the uniform estimates near zero and infinity. The gamma product fixes the integer offsets needed to match the two endpoint counts to the central phase intervals. The signs at the old zeros give the asserted orientation for both changes of degree. The paper distinguishes a threshold depending on the two parameters from the subsequent uniform real-rootedness result. Introducing the final endpoint sign count with “For each fixed endpoint index” would emphasize its quantifier.

## No full row

In `no-full-row.tex` I checked the normalization, determinant expansion, nesting under perturbation, and removal of zeros at the origin. The multiplier argument proves simplicity for every nonzero root of each pencil member. The derivative cancellation is justified because the transformed older polynomial already has simple nonzero roots. Saying this explicitly would help readers. I recomputed the obstruction at exponent four as $-205/4608$. The text correctly separates that obstruction from the positive four-column theorem.

## Three columns

In `three-column-all-rows.tex` I checked the factorization, phase limits, contour jumps, error margins in both angular ranges, the final sign when three divides the row count, and the invertible multiplier argument. A fresh transfer over the seven allowed binary rows and an independent inclusion–exclusion computation agreed after normalization for $0\le n\le20$. Rational signed remainder chains for both polynomials gave a nonzero terminal constant and variations $\lfloor 2n/3\rfloor$ and zero at negative infinity and zero, respectively. The later corank-one result is correctly applied only to the original enumerator.

The three papers distinguish their mathematical conclusions from the components described as formally checked. This reading did not audit the proof assistants.

## Editorial follow-up, 22 December 2026

The endpoint index is now explicitly fixed. The pencil argument states why the derivative is nonzero. The three-column paper explains what the later corank-one theorem covers. The corank-one checker passed 275 rows, 3,575 determinant samples and 242 consecutive pairs. The three-column verifier matched the 20 archived rows.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1090/proc/13927
- https://doi.org/10.4007/annals.2009.170.465
- https://doi.org/10.46298/dmtcs.2321
- https://doi.org/10.7153/oam-01-18
- https://press.princeton.edu/books/ebook/9781400831159/complex-analysis
