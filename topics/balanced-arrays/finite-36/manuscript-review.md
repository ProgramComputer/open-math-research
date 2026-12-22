# Independent manuscript reading

On 22 December 2026 a fresh agent compared the manuscript with [Alexandersson’s question](https://github.com/PerAlexandersson/RealRooted/issues/2005) and the [SymCat statement](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays). The theorem gives simple negative zeros through height 36 for $d\ge2$. The single-column polynomial is $(1+q)^n$, and degree zero is vacuous. This leaves the unrestricted question outside its scope.

I compared the cited statements at `2148c7e6` for heights through 35, the two endpoint caps, the forbidden full row, four columns with cap two and degree at most fourteen. The endpoint argument is independent of its source’s 24-row cutoff. For normalized log-concavity I checked the paired-column multiplicities and the two coordinate comparisons against [Kahn and Neiman, Section 4, Lemma 8, p. 9](https://arxiv.org/pdf/1001.0610v1#page=9). I checked the geometric-node proof and $(37/36)^{72}>4$.

Independent integer loops reproduced the table counts of 68, 33, 1, 211, 288 and 28. The residual pairs matched the two archived vector files exactly. Their degrees sum to 617. I computed the 144-bit dyadic numerators and evaluated the scaled polynomials directly by summing integer powers. All 589 internal tests gave increasing nodes and the asserted strict signs.

I checked the labeled multiplicities in the clipped-capacity recurrence and in inclusion–exclusion. Say that a transition is rejected when a prescribed row exceeds its zero allowance. To connect the corank-two shortcut to the general argument, explain that the prescribed rows’ zero sets in distinct columns are disjoint. For $b$ prescribed rows and column counts $s_i$ of these zeros, the multiplicity is $b!/((b-\sum_i s_i)!\prod_i s_i!)$ when $\sum_i s_i\le b$.

I found no substantive gap. This was an agent-assisted review of the mathematical text, reduction and archived signs. I did not independently regenerate all coefficients, reprove the earlier theorems, inspect PDF layout or check a formal proof.

## Editorial follow-up, 22 December 2026

The paper states the rejection rule for overloaded rows and derives the corank-two product. The integer and Sturm checks on the archived vectors agree. The audit confirmed all 56 low-quota counts and 617 positive leading Bézoutian minors. The full coefficient replay matched every one of the 645 coefficients across 28 polynomials. There were 220 comparisons by corank-two inclusion–exclusion, 350 by the clipped C++ column transfer and 134 by the defect histogram. These counts include 59 overlaps. The independent reader checked the archived signs separately.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
