# Independent manuscript review of odd-order stabilization

**Agent-assisted blind review, 25 December 2026.** I reviewed the anonymous manuscript *Finite history suffices for optimal threshold factors at every odd order* (TeX SHA-256 `4501f607041134da557b3c2f9bc5699d177201d9dcc095195826ea31980b18cf`). I read the mathematical argument independently of the formalization and other reviews. I did not evaluate Lean coverage.

**Verdict.** The proof establishes [David I. Ketcheson's Conjecture 4.5.1, dissertation §4.5.3, p. 48](https://faculty.washington.edu/rjl/students/ketcheson/thesis.pdf#page=70). For each positive stage bound $s$ and each positive odd order $p$, some finite $k_0$ satisfies $R_{s,k,p}=R_{s,k_0,p}$ for every $k\ge k_0$. I found no mathematical gap. The conjecture asks for equality of optimal values. No uniqueness claim or explicit bound on $k_0$ is needed.

## Checks

- The polynomial tuple, degree bound and exponential order test match (2.15)–(2.17) on p. 13. Continuity gives the closed endpoint in Definition 3.2.1. The constant moment is essential for the convex hull argument. The printed ranges in (2.19) and (4.8) omit it, but (2.17), (4.9a) and [the author's journal correction, item 1](https://github.com/ketch/quarto-site/blob/46dda6148907188784015c68ed546adb857141c4/papers/2009_monotonicity-glms/index.qmd#L14-L18) support its inclusion. The Taylor basis and the tests on $(k-x)^m$ give both implications for every positive radius.
- The nearest point of each finite convex hull yields strict signs. Normalizing the nonconstant coefficients prevents the zero polynomial in the nested intersection. Only weak signs survive this step.
- In the division lemma the factor removed comes from $q/x$, preserving the zero at the origin. At the exceptional lag $i=a=1$, the left sign of the quotient makes its first nonzero stage positive. The product identity precludes this before stage $s$. This covers multiplicity exactly $s$ as well.
- Two multiplications by $x-A$ reverse signs twice through lag $A$. Beyond $A$, every denominator used in the finite correction is strictly positive. Restoring degree $p$ gives a common positive value at reciprocal lag zero for all stages. Joint continuity then controls the tail before the perturbation is fixed. The remaining tests are finite. Thus any missed positive radius has an open interval of missed radii around it. The supremum argument and zero padding follow.

## Readability and attribution

The roadmap explains why a direct limit of weights may lose moments. The named lemmas, first-order example and separate treatment of the exceptional lag make the proof accessible to a graduate reader. I recommend three minor changes.

1. Explicitly flag the missing zero index in the two dissertation displays above. This will help readers who follow Definition 4.2.1 literally.
2. Credit the earlier quadratic multiplier in [Németh and Ketcheson, v2, proof of Theorem 6.1, Step 3, p. 20](https://arxiv.org/pdf/1504.03930v2#page=20). The manuscript already credits their one-stage theorem. Its distinct contribution here is a fixed-radius construction preserving every stage through $s$.
3. Illustrate the even-order remark with $s=r=1$ and $p=2$. The polynomial $x$ has weak signs. Any quadratic candidate $q=ax^2+bx$ must have $a>0$, yet $(T_1q)(1)=-a<0$.
