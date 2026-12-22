# Long-cycle excedances manuscript review

December 22, 2026. Independent agent-assisted reading of the revised manuscript, its TeX inputs and selected rendered pages of the 63-page PDF, concentrating on Sections 17–18 and Appendices A–M. I did not consult the Lean sources or earlier review reports.

## Statement and assembly

The conclusion answers [Alexandersson’s stated question](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/0561796d967ec01ab739a53449a759a18103a3f9/tex-source/realRootedOpenProblems.tex#L37-L51). The lower size is $n$, so a result stated at upper size $N$ first applies at $N=k+1$. The two reduced rows have degrees $n-2,n-1$ and constant term one. Restoring one common zero gives the claimed weak interlacing. The written split credits Bowen Zuo for $4,5,6$ and acknowledges overlap at $3,7$. The separate formal split at $7/8$ agrees with [SymCat’s attribution](https://www.symmetricfunctions.com/realRootedWords.htm#conjLongCycleExcedances). The parameter in [Rakotoson and Rakotondrajao, Section 5, Theorems 30–32, pp. 16–17](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=16) is $k-1$ for the unreduced rows.

I found no missing range at the insertion boundary $n=4k$, the large-size overlap $44\le n/k\le48$, or the joins at $250/251$, $1000/1001$, $9999/10000$ and $n/k=20$. The first-hit argument works without monotone phase. In Appendix M the 64-term checker certifies a whole interval. The 60-term check suffices separately because adjacent bracket endpoints force one new root in each complementary gap, exhausting the degree after reflection.

## Checks and corrections

- I ran `python3 -I -B verify_threshold_three.py` and `python3 -I -B verify_cycle_deletions.py` from the topic folder. Both passed for 399 rows, with 398 adjacent pairs and 39,800 brackets.
- Direct counts give 6,328 prefix pairs at $k\ge7$ and 693 additional pairs. I independently counted the Appendix M entrances for each $251\le n\le1000$ and $\lfloor n/20\rfloor\lt k\le\lfloor n/4\rfloor$. I enclosed $\pi$ between consecutive multiples of $10^{-15}$ using Machin’s formula, then bounded the sine by its alternating polynomials of degrees 15 and 17 at outward-rounded arguments. The bounds decided each entrance comparison. This gives 93,902 pairs, 82,395 with intervening gaps, 541,199 gaps and maximum $J=33$.
- I checked the corrections to the first-transition citation, equation numbering, threshold-three command, scope of the stronger lag estimate, unreduced-row notation and the constant gamma polynomial in D.2. Appendix J.2 now restricts the derivative supremum to the finite vertical segment. Appendix M.5 now redirects the fresh run to the file actually read by the coverage checker. The revised equations and command are legible on pp. 59 and 62.

## Assessment

The revisions resolve my concerns about the assembly and reproducibility instructions. The reading still relies on the cited detailed estimates, especially the transition at $n=2k-1$, the three-cycle bounds and the small-threshold contours. I checked the joins and selected inequalities, without rederiving every scalar bound or rerunning the full finite sign calculations. This review supplies no separate formal verification.

## Editorial disposition

All requested corrections are incorporated. The restored Section 17 comes from the [reviewed assembly](https://github.com/ProgramComputer/open-math-research/blob/97b252e4e9a8c53cda29bff6c95fb0bcbd8d8c37/topics/long-cycle-excedances/all-large-cutoffs.tex), following [PR #218](https://github.com/ProgramComputer/open-math-research/pull/218). The new appendix collects thirteen range calculations. The article now distinguishes the two cutoff splits on pages 1 and 38. A clean Tectonic 0.17.0 build produced 63 pages. Every page was rendered for inspection. TeX reported no unresolved references or overfull boxes. The citation checker confirmed the pinned Git objects, external URLs and current SymCat anchor. The earlier assembly report's conditional finding was [resolved separately](all-cutoffs/final-review/amendment.md).
