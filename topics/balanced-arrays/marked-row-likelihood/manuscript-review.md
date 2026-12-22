# Independent manuscript review of marked-row likelihood

Agent-assisted reading on 22 December 2026 of `marked-row-likelihood/paper.tex` at `2148c7e6`. The balanced-column application addresses a sufficient range of [Alexandersson’s conjecture](https://github.com/PerAlexandersson/RealRooted/issues/2005). It leaves the unrestricted parameter range open.

I checked the weighted pairing factor, the vertex demands against [Kahn and Neiman, §4, Lemma 8](https://arxiv.org/pdf/1001.0610v1#page=9), and equality at the all-cells monomial. In the second comparison, fixing both masks gives independent uniform subsets in the chosen column. Vandermonde’s identity gives the claimed removal probability. The weak comparison and interval support justify cancellation at intermediate sizes. The insertion count, saturation bound and final factor-four argument work after restricting both size sums to the cap.

Theorem 2 needs explicit nonnegative real weights, including on the marked cells, and integer margins between zero and the height. With two rows and columns, unrestricted rows and all weights one except −1 on the marked first cell, take margins (0,1) and (1,1) and sizes 0 and 1. Its inequality would give 1 ≤ 0. The companion `binomial-odds.md` gives the intended hypotheses. Explain the case of a zero target product before conditioning. Link the separate million-row proof directly and state that all 508,000 roots there are simple and negative.

I found no further gap in the stated comparisons under the intended hypotheses. This review excludes the separate numerical certificate, formal sources and rendered PDF.

## Editorial follow-up, 22 December 2026

The second theorem now specifies nonnegative weights on all cells and feasible integer margins. The proof treats vanishing target products before conditioning. The numerical application links the separate complete proof.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1002/rsa.20395
