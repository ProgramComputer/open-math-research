# Independent manuscript review of the quadratic row bound

22 December 2026. Agent-assisted reading of the README, manuscript and all four inputs at `2148c7e6` independent of prior assessments and formal proofs.

## Finding

The argument supports the theorem for $d\ge2$, $1\le r\le d$ and $n\ge Cd^2$, and the corollary for $r\le c\log n$ at sufficiently large $n$. The constants are existential. Both statements concern simple negative zeros of the array enumerator in [Per Alexandersson’s original question](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays).

## Mathematical checks

- The contradiction argument needs only sequences with $n/d^2\to\infty$. For $k/d\to c_0>0$ finite, the lower comparison separates at $\lceil\log d\rceil$. Below that cutoff, the maximum margin product is $O(d\log d)=o((dk)^{2/3})$ and the normalized variance product is $O(\log d)$, as required in [Greenhill, McKay and Wang, Corollary 5.2](https://web.maths.unsw.edu.au/~csg/papers/irregular-final.pdf#page=33). Telescoping the product of reweighting factors controls the conditional exponential moment even when the cap grows. Above the cutoff the factorial bound controls both the cap violation and the change in tilt.
- For the interior integral I checked the use of the symmetric difference law, the Haar projection onto relative angles, the two quartic bounds and the Gaussian cubic cancellation. The principal log correction has size $O(d/\sqrt n+d^2/n)$. The odd-phase losses are summable. This gives the required error on the scale of a single principal contribution.
- Near saturation the node identity forces $nh\ge(1-o(1))d$ at every internal index, including $D-1$ when $nr/d$ is integral. For bounded $nh/d^2$ the retained odd multiples have the same signed real part up to a vanishing relative error. Their total amplitude and the discarded tail share the factor $1+d/\sqrt{nh}$. The single change of test radius has limiting log gap one.
- For the corollary, when $n<Cd^2$ the rank-dependent input applies for $\varepsilon=1/10$ and $c\le1/(CB^2)$. The small-rank alternative holds for all sufficiently large $n$.

## Exposition and limits

Use “square of the mean squared chord” in the pair comparison. The random variable there is the squared chord. Correct the bare references to equations (S6), (S7) and (S8). Explain before the proof why several odd phases can contribute near saturation. Add the manuscript date, AI disclosure and bibliography to the ProgramComputer credit.

The [later uniform theorem](../eventual-all/README.md) excludes infinite sequences of distinct counterexamples. Give the older restrictions on such sequences only as historical motivation. I used the orientation, unrestricted, fixed-cap and rank-dependent results as stated. I did not verify a formal proof or independently audit those prior theorems.

## Editorial follow-up, 22 December 2026

The outline explains why several odd phases can contribute near saturation. The pair comparison now takes the square of the mean squared chord. The references to (S6), (S7) and (S8) use their equation labels. The historical restrictions on counterexamples are distinguished from the later uniform theorem.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
