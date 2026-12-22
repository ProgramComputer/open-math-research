# Independent manuscript reading

On 22 December 2026 a fresh agent read the converted manuscript and compared its definition with [Alexandersson’s ordered-partition conjecture, lines 421–429](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/b4a005205cfd78dd987facedf2e1916ef1e308fd/tex-source/realRootedOpenProblems.tex#L421-L429). The proof covers each linear old row $j\le n<2j$, including the first quadratic new row. Its moment result applies to any fixed nonempty set of positive block sizes.

I checked the principal parts at $\log 2$, the Cauchy estimates, the two convolutions and the lower bound after retaining just the summand of size $j$ for $j\ge9$. At $r=8$ the displayed error sum is less than $0.076$. Independently, with rational arithmetic, I generated the unrestricted coefficients from the reciprocal series and convolved them for its square. For $0\le r\le7$ the smallest consecutive ratio for the square is $954137/593128>3/2$. I evaluated the first-block recurrence divided by $n!$ at the old linear root for every $2\le j\le8$ and $j\le n<2j$. Each old value was zero and all 35 new values were negative.

I found no gap in the proof for positive moment orders. Specify $k\ge1$ in the opening moment statement because the zeroth moment is constant. Define $X_n$ as the marked block count before the expectation formula. The split between the moment comparison and the extra quadratic term helps readers see why the final step needs its own estimate.

This was an agent-assisted review of the mathematical text. The recurrence check was independent of the supplied code. I did not review the PDF layout, verify later external claims or check a formal proof.

## Editorial follow-up, 22 December 2026

The theorem now requires positive moment order and defines the marked count before the moment formula. The exact first-block recurrence reproduced the 28 same-degree signs and all seven degree increases.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
