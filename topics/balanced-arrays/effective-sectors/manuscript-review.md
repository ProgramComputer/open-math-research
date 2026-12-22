# Independent manuscript review, 22 December 2026

Agent-assisted reading of “Effective real-rootedness sectors for balanced arrays” at `a7e3b580` and its December revision, independent of earlier reports and formal proofs.

**Verdict.** The all-row sector and the two effective bounds follow under their stated hypotheses. These are partial results on [Alexandersson’s unweighted question](https://github.com/PerAlexandersson/RealRooted/issues/2005). I checked the geometric signs, the local curvature errors, the [triple product](https://dlmf.nist.gov/20.5.E9) and the [theta transformation](https://dlmf.nist.gov/20.7.E33). Odd truncation leaves nonnegative alternating tails.

I reran the rational comparisons, the integer and binary64 sweeps for all three settings, and the exact refinement. Both sweeps found the same 100 unresolved minimum caps among 50,824 pairs. The order counts 37, 47, 14 and 2 at orders 1, 3, 5 and 8 account for every such pair. The offset and 95 percent passes had no misses.

**Revision checked.** The sweep omits full and corank-one caps. The revision cites the latter theorem and proves the former. After reserving the first $n$ factors the limiting multiplier is $n!/(n+k)!$, so degree and constant survive. Rolle’s theorem then gives simplicity. The revised negative-association argument applies to decreasing functions on disjoint cells.

**Exposition.** Distinguish the logarithmic theorem’s scope from the later square-root and effective all-cap ranges. No remaining mathematical gap found. This review did not repeat the separate through-35 certificate or give formal verification.

## Editorial follow-up, 22 December 2026

The text now gives a full-cap proof, cites the corank-one endpoint and explains why negative association applies to the finite sweep. It records both later dimension bounds and their different hypotheses.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
