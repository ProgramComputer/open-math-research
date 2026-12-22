# Independent manuscript review, 22 December 2026

Agent-assisted reading of “Fixed Jacobi–Trudi minors of balanced-array counts” at `a7e3b580`, independent of prior reports and formal proofs.

**Verdict.** Both decision procedures are valid. The 18-box result concerns unit weights. The bounded calculation leaves larger minors to be checked for [Alexandersson’s question](https://github.com/PerAlexandersson/RealRooted/issues/2005).

I checked the two-copy balancing input, the inversion swap and factorial telescope, the bound on occupied row labels, and the Littlewood–Richardson reduction. In a separate exact calculation I generated all 1,596 nonempty straight partitions, checked each applicable dimension cutoff by summing odd terms with a subset recurrence, and reconstructed every one of the 5,581 residual vectors. I added each allowed last row to counts indexed by sorted column sums, evaluated straight determinants at all integers from zero through $dS$, and compared with the archived binomial expansions. All agreed and every coefficient was nonnegative.

**Revision checked.** The inserted pairing proof has the correct dummy multiplicities and the gain is minimized at zero common cells. The revision gives replay commands and credits Alan Sokal for [Conjecture 5.1 as recorded by Angarone, Kim, Oh and Soskin](https://arxiv.org/html/2511.08969v1#S5.Thmthm1), with $0\le s\le d-1$. For clarity, give the integer parameter ranges and define the cell variables shared by the factors at the outset. No mathematical gap found. This review does not establish formal verification.

## Editorial follow-up, 22 December 2026

The paper supplies the paired-cell comparison, specifies shared cell variables and credits Sokal for the conjecture recorded by Angarone, Kim, Oh and Soskin. It gives the exponent range explicitly.

Each PDF was built in an empty directory with Tectonic 0.17.0 and inspected after rendering. The check covers missing inputs, citations, cross-references, overfull boxes and byte agreement with the reviewed copy. The review record also pins the topic documents used to compare scope. This editorial check makes no change to the formal coverage.

Some publisher redirects or access restrictions prevented a clean automated HTTP pass. The affected references were checked separately by identifier. A publisher may still restrict access to the full text.

- https://doi.org/10.1007/BF02786970
