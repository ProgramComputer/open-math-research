# Independent manuscript reading of uniform eventual interlacing

Agent-assisted review, 22 December 2026. I read `uniform-eventual/paper.tex` at `a7e3b580` independently of formal proofs and prior reports. I checked the stated inputs against the cited renewal and comparable-threshold arguments. I found no substantive gap in the uniform eventual theorem.

## Scope and argument

The theorem gives one existential old-size cutoff for all thresholds $j\ge2$. It leaves the finite exceptional range undetermined. [Alexandersson’s question](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#openProblemsSetPartitions) asks for every size. Distinguish Fang’s November unordered result from [MathLab’s December release under Chengyi Fang, Chapter 2, Theorem 1, p. 5](https://doi.org/10.5281/zenodo.25117011). At $a=1$ the factorial weight orders all blocks. Shift one gives precisely the required comparison, including constant rows. The status is “external proof reported, independent check pending.” This reading checked that specialization only. [Schubr, Theorems 1.2–1.4](https://doi.org/10.5281/zenodo.24575152) gives related fixed and proportional ranges.

The rank conversion $k=m-h$ uses reversed rank zero for the largest original modulus. A degree increase shifts the matching reversed index by one. I checked the initial count at the double pole, the gain in the adjacent contour difference, the theta winding numbers and signed derivative limit, and the sparse estimate for the exceptional coefficient at a degree increase. In the two dense regions the same physical pole has the same residue amplitude after positive dilation. This identifies common bands for both rows. The variance comparison and subsequence argument exhaust the possible rank sequences. No executable cutoff or Lean or Rocq proof follows from this argument.

## Requested clarifications

- In the bounded-radius complex argument, write the analytic divisor as twice the square root of $K(z_+)K(z_-)(z_+z_-)^{-n}$, choosing the branch positive on the real axis. Taking absolute values off that axis would invalidate the Cauchy derivative estimate. The preceding section already gives the intended analytic construction.
- State the substitution in [DLMF 20.5.9](https://dlmf.nist.gov/20.5.E9) at the product formula. The DLMF nome is $\sqrt q$ and $p^2=z/\sqrt q$. Attach the stray citation to that sentence.
- Point directly to the cited renewal estimates (1)–(3) and the two fixed-rank carry bounds at their uses. Keep the real ratio $n/j$ distinct from the integer degree in the rank comparisons. Replace the three literal Markdown emphases in TeX with ordinary text.

## Editorial follow-up, 22 December 2026

The paper now specifies the analytic square-root branch and factor of two, the theta substitution and the relevant renewal estimates. It distinguishes the earlier unordered theorem from Fang’s December report.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
