# Independent review of the spectral obstruction

24 December 2026. Agent-assisted review. **Pass** for the two rules and terminal condition in [the expansion test](../expansion.md). No Lean or Rocq verification.

I ran `python3 -B check.py` and obtained `PASS`. Separately, I read [the generator list](steps.txt) as an indicator vector of length 8,192, checking for duplicates, zero and out-of-range entries. I recursively transformed the even and odd positions and concatenated the sums and differences of the two transforms. This integer Walsh transform gave degree 312 and minimum eigenvalue −100 with multiplicity one. The eigenvalue cubes summed to zero. This counts closed walks of length three, independently confirming triangle-freeness.

The centered indicator bound gives independence number at most 1,988. For each translate of an independent set, maximal cardinality forces the closed neighborhood to contain at least as many members of a fixed maximum independent set as the translate has vertices. Averaging gives a closed neighborhood at least 4.12 times as large. Projection preserves the resulting strict open-neighborhood bound under every positive integer blow-up.

Every maximum packing uses all spokes because the base admits a perfect matching. There are no units or pages. For any perfect matching, a contracted pair has at least 311 distinct neighboring pairs, so every component fails the terminal size test. Even if an owner in the first rule chooses its base, it leaves a spoke unpaid. Taking one such endpoint per owner in the first set gives an independent set. Any edge between selected endpoints or to a pair outside both sets would be an unmatched base with both spokes unpaid. Hence its neighborhood has at most three times its size, a contradiction. No owner qualifies for the second rule.

The [proof](proof.md) therefore excludes this deletion strategy for every maximum packing in the family. All spokes except one already give a strict Tuza bound. The fan theorem applies here because there are no relevant units. The general conjecture remains open.
