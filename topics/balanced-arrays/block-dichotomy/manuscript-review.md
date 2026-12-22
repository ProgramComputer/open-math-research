# Independent manuscript review, 22 December 2026

Agent-assisted reading of “A divisibility criterion for real zeros of balanced arrays with two blocks” at `a7e3b580`, independent of earlier reports and formal proofs.

**Verdict.** The argument proves both directions and the quantitative claims for the stated hereditary row rule. The fixed-height limit in the number of ordinary columns is essential. The obstruction does not disprove [Alexandersson’s uniform-cap conjecture](https://github.com/PerAlexandersson/RealRooted/issues/2005).

I checked the minimum special-row construction, the comparison of the outer binomials, the alternating sample signs and the strict drop in the ceiling increments. Allowing finitely many remainders for fixed $H$ gives the claimed progression at every sufficiently large height. The zero-padded coefficient induction rules out real splitting after a reversal.

I independently counted rows of each possible singleton and pair type for the example at height 100 using multinomial coefficients. I recovered the three bases $962598,820,1$, the first reversal at width 26 at quota 39, and the strict lower bound that persists at larger widths.

**Exposition.** Make the abstract’s quantifiers match Theorem 1. Divisibility is equivalent to eventual splitting for every fixed height taken together. For example, a single height giving a constant polynomial cannot detect divisibility. The revision pins the example package. A direct replay command would help. No proof gap found. I did not audit the Lean statement or build.

## Editorial follow-up, 22 December 2026

The abstract now places the quantifier over heights inside the divisibility criterion. No new formal coverage is asserted.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
