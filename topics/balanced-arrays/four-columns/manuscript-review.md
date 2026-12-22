# Independent manuscript review, 22 December 2026

Agent-assisted reading of “Real zeros of four-column balanced arrays with row cap two” at `a7e3b580`, independent of earlier reports and formal proofs.

**Verdict.** The proof covers the all-height $U(2,4)$ question in [Alexandersson’s issue 2005](https://github.com/PerAlexandersson/RealRooted/issues/2005). It gives simple negative zeros. It does not prove consecutive interlacing or the unrestricted conjecture.

**Correction checked.** Equation (1) defines a falling factorial. The Gaussian moment in Section 2 and the incomplete-gamma bound in Section 3 require rising factorials. For example, the second radial moment uses $15/4$, whereas the falling convention gives $3/4$. I checked that the December revision uses the rising product in both formulas, consistent with the subsequent constants and `small_constants.py`.

I checked the matching counts, tail parities, torus normalization, local error terms, opposite-pair estimate and phase join. Continuity suffices to select the ordered nodes. With python-flint 0.9.0 I verified archive hashes and reran the rational constants, 2,048 compact cells, 64 join cells and 40 lower certificates. The integer prefix checker reconstructed 71,289 coefficients and checked 70,225 signs through row 532.

**Exposition.** The revision credits the prior eventual claim, pins the replay materials and adds AI credits. Section 3 should refer directly to Section 2 wherever the original text said “companion note.” I found no further proof gap. This review covers the written proof and those replays.

## Editorial follow-up, 22 December 2026

Equation (1) retains the falling factorial. The Gaussian moment and tail formulas now use explicitly defined rising factorials. This agrees with the checkers. Three old pointers to a companion note now refer directly to Section 2.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
