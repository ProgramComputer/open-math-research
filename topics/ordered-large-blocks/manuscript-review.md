# Independent manuscript reading of the five ordered-partition papers

Agent-assisted review, 22 December 2026. I read the five TeX manuscripts at `a7e3b580` without consulting formal proofs or earlier reviews. I found no gap in their stated analytic conclusions.

## Scope and credits

[Alexandersson’s question](https://www.symmetricfunctions.com/realRootedOpenProblems.htm#openProblemsSetPartitions) concerns all ordered blocks and consecutive rows. The November formulation included threshold two, as recorded in [Schubr, p. 1](https://doi.org/10.5281/zenodo.24575152). The current catalog credits Abdelli for two and asks about thresholds from three. These five papers cover every size at two, three and four, and sufficiently large sizes at each fixed threshold. The edge and distribution results have separate content. The companion uniform theorem supplies a single existential cutoff.

Revise unqualified statements that the all-size problem remains open. [MathLab, directed by Chengyi Fang, v1.0.0, Chapter 2, Theorem 1, p. 5](https://doi.org/10.5281/zenodo.25117011) reports the complete claim. I checked the statement and specialization. At $a=1$ the weight is $b!$ for $b$ blocks. Shift one gives the required order. The status is “external proof reported, independent check pending.” I did not audit the external proof or its computations. Credit Schubr’s Theorems 1.2–1.4, p. 2, Bowen Zuo’s three threshold papers, [Abdelli’s revised scope](https://doi.org/10.5281/zenodo.25153586) and Cinna Davis’s [two edge results](https://github.com/1337isnot1337/solved-conjectures/issues/108). Abdelli’s threshold-three result excludes two-element blocks.

## Mathematical reading and exposition

- At two the endpoint phases and uniform relative error suffice without assuming a monotone phase. I independently reconstructed the row at size 20. Inverting the rounded plot intervals under $x=244q/(1+q)$ and bisecting with exact signs to width $10^{-10}$ confirmed all ten steps.
- At three the modulus gap controls the real pole. Cancellation at old roots gives the consecutive signs. State the conjecture explicitly in the introduction. “This property” currently refers to degree and coefficient positivity. The hyper-Bessel parameters satisfy the positivity hypothesis of [Baricz and Singh, Theorem 2](https://arxiv.org/pdf/1702.00626#page=4). The derivative cycle supplies simplicity and the strict order at the wrap.
- At four the argument-principle count, two-pair determinant, phase perturbation and finite overlap cover both degree cases. Explain the signed remainder induction from the constant pair up to the two input rows.
- In the sharp-edge paper the positive-real-part estimate gives positivity by the Fejér integral. The pole expansion and differentiated sinc limit give the stated fixed-rank constants. Distinguish real-root ordering from ordering among all complex zeros.
- In the fixed-threshold paper restrict the angular comparison explicitly to $j\ge4$. Define the critical radius and parameter before invoking the double pole. Cite the sharp-edge theorem and the threshold-three paper’s final section precisely. The winding count and the cut leave exactly the required number of exterior roots.

With Python 3.13.5 and python-flint 0.9.0 I ran `python -IBO` on the byte-matched scripts in `code/`. The threshold-two check passed 105 rows, 104 pairs and 24 residue tests. The threshold-three check and separate replay passed through rows 94 and 96. The threshold-four effective check passed 51 interval exclusions and 200 pairs through row 200. The angular and lower-edge checks passed all 27 rectangles and the rational edge comparisons. These checks supply no new formal coverage.

## Editorial follow-up, 22 December 2026

The revision gives the exact threshold-three question, explains signed remainder induction and distinguishes the ordering of real roots. The fixed-threshold argument now states the angular range, defines the critical parameters and locates both edge inputs. The status note separates external claims from this project’s checks.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1109/TC.2017.2690633
