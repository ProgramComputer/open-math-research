# Reader report on the planar Kakeya gauge criterion

Fresh agent-assisted review, 22 December 2026. I read [the manuscript at 2148c7e](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/kakeya-exact/paper.tex) independently of the formal sources and earlier reviews. This assessment covers the argument and exposition in the manuscript.

**Finding.** The two alternatives in Theorem 1 follow for the compact class and right-continuous gauges specified in the paper. The conclusion about an exact gauge is a statement about that whole class. It permits different measures for individual examples in the divergent case.

I checked the ordered-pair count, both Cauchy–Schwarz steps and the use of right continuity to pass to finite open covers. Charging the original enlarged diameters avoids any assumption of doubling. In the reverse direction, discarding small weights costs a summable tail at each stage. The remaining weights give windows wide enough for the digit-tail estimate. Refinement to the chosen diameter cancels the prefix count. The digit blocks are disjoint across stages, so the successive covers apply to one compact set.

**Readability.** The two estimates for the weights explain why the same series serves both arguments. The distinction between auxiliary squares and Hausdorff covers is especially helpful. I found no required correction.

## Editorial follow-up, 22 December 2026

The reader raised no substantive objection. The revision supplies a matching PDF, a dated source record and reproduction instructions.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1112/S0024609398005372

## Independent manuscript review, 24 December 2026

An agent unfamiliar with the argument read the six-page revision without consulting the formal proof or earlier reviews. This review covers the mathematics and exposition only. Theorem 1 answers the exact class question in [Molter and Rela, §1, pp. 2–3 of the preprint](https://arxiv.org/pdf/0904.2710v2#page=2). Their right-continuous gauges include the continuous gauges of [Rela, §§1.2 and 2.2](https://arxiv.org/pdf/1305.3752#page=9). Corollary 1 also holds. I found one missing index restriction in the statement of the auxiliary incidence bound. Every application satisfies it.

- **Lemma 1 and the lower bound.** Specify that $m$ is a nonnegative integer when introducing $T=2^m$. Otherwise $m=-1$ makes the asserted upper bound zero. The group counts give $3\cdot17\cdot5=255$, including the closest directions. The pixel count and weight estimate give $16\cdot255\cdot10\cdot2=81600$. Enlarging each diameter separately and charging the enlarged half-side handles singleton sets and avoids a doubling assumption.
- **Construction and Lemma 2.** The allocation example explains the two uses of the quadratic cost. Discarded indices have summable weight at each stage. The blocks are disjoint, so all stages cover one compact set. For binary digits $e_i$ of $(1+\lambda)/2$, choosing $\sigma_i=2e_i-1$ realizes slope $\lambda$, including $1$ via all ones. Swapping coordinates supplies the steep and vertical directions. The tail bound $32\rho$, refinement to diameter $d$ and total cost $4\cdot10^6/(n+1)$ are valid.
- **Corollary 1.** The square-root differences telescope. At shared endpoints the multiplier takes the larger value, preserving both right continuity and the required weight bound. The final countable union uses a common diameter cutoff and summable budgets, so no measurability assumption enters.

The numbered lemmas and separate verification section make the proof easy to navigate. The rendered pages are legible. The main opportunity to simplify is in §5.1. The first uncontrolled offset is at least $D$. Bounding controlled terms by $(i+1)a$ and the others by $3$ gives a direct tail estimate

$$
2^{-k}\left(a\sum_{i\ge0}(i+1)2^{-i-1}+3\sum_{i\ge D}2^{-i-1}\right)
=2^{-k}(2a+3\cdot2^{-D})\le5\rho,
$$

since $2^{-D}\le D^{-2}\le a$. This shows directly why the extra digit positions suffice and permits the same larger squares. I also recommend showing the cancellation $2^{2k}(265\rho/d)^2=265^2(a/d)^2$ when counting all prefixes and subintervals.

### Follow-up on the revised text, 24 December 2026

I rechecked the revised source and all six rendered pages. The restriction to nonnegative integer $m$ resolves the issue in Lemma 1, including the single group at $m=0$. The allocation $L=w_j/S_n$ gives both $L\ge1/D_j$ and the required total cost. The sign formula now accounts explicitly for the endpoint slope. The shorter tail estimate gives $5\rho$, so the prefix variation raises the displacement bound to $6\rho$. The retained half-side $33\rho$ suffices. Subdivision gives side length at most $d/4$, and the displayed cancellation correctly counts the cover over all prefixes and subintervals. The added factorization explains the telescoping estimate in Corollary 1. The equations and surrounding text are legible. I have no remaining mathematical or exposition objections.

### Editorial response

I applied all three suggestions to both the manuscript and the written proof. The old theorem and Lean proof still use the same hypotheses. The auxiliary estimate in Lean derives the coefficient 255 before rounding up. The manuscript now carries 255 through the next estimate. The shorter geometric tail argument justifies the same square sizes as before.

A clean build used Tectonic 0.17.0. The automated URL pass reached the cited sources directly or by pinned Git object, except for the Keich redirect and the Rela publisher error. The [Keich record](https://api.crossref.org/works/10.1112/S0024609398005372) and [Rela record](https://api.crossref.org/works/10.1007/978-3-0348-0648-0_27) confirmed the authors, titles, dates and pages. The access restrictions are recorded here because they can recur when running the optional network check.
