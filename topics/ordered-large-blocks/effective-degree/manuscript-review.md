# Independent manuscript reading

On 22 December 2026 a fresh agent read the converted manuscript against [Alexandersson’s ordered-partition conjecture, lines 421–429](https://github.com/PerAlexandersson/symmetricfunctions.com/blob/b4a005205cfd78dd987facedf2e1916ef1e308fd/tex-source/realRootedOpenProblems.tex#L421-L429). The hypothesis $j\ge J_d$ depends on the old degree $d=\lfloor n/j\rfloor\ge2$. Each covered pair has the claimed strict order in increasing modulus, including when the new degree is $d+1$.

I checked the affine change of variable, the coefficient and forward difference estimates, and the projective signs of orders $d$ and $d+1$. I compared the inputs with the [finite-volume simplicity and motion argument](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/ordered-large-blocks/proportional-window.md) and the [coefficient increment lemma](https://github.com/ProgramComputer/open-math-research/blob/2148c7e64d02e5e05661a2ad799d0e9541ad9ae0/topics/ordered-large-blocks/bounded-degree/proof.md). Changing the activity sign reverses the finite root derivative. The increment lemma applies by nonnegative convolution at residual $sj$.

I checked the resultant norm estimates, the factor at $s=0$, separation, the last root near $y=1$, and the simplification of $J^*$ to the stated bound. The separate last-root argument is necessary because the projective difference vanishes there in the limit. Its coefficient estimate supplies the missing strict sign. I found no substantive gap. For readability, introduce the projective change by saying that it moves an escaping root to the finite endpoint $1$. Distinguish the separate low-degree certificates from the proof of the general estimate.

This was an agent-assisted review of the mathematical text and the use of the cited inputs. I did not reprove all supporting results, replay the separate low-degree certificates, inspect PDF layout or verify the external all-size claim. No formal verification is implied.

## Editorial follow-up, 22 December 2026

The paper explains why the projective coordinate puts the escaping root at a finite endpoint. It separates the analytic bound from the four certificate replays, which accepted 9, 33, 244 and 2,203 cells respectively.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.
