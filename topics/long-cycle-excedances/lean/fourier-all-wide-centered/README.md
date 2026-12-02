# Centered signs for all cutoffs above seven

For $n\ge10000$, $k\ge8$ and $n\ge48k$, the theorem gives both [centered phase inequalities](../fourier-centered/README.md) at every height $s\ge0$ with $n\pi^2\ge s^2+\pi^2$. At a zero of the original strict-excedance enumerator, the original successor row has the sign of the principal sine. The finite and unbounded cutoff ranges use the same contour normalization and conjugate-pairing argument. [Original-row statement](RepositoryAllWideCenteredRows.lean)

Lean 4.33.1 checked the original-row theorem with its actual finite and large-cutoff bounds. The verification record gives the dependency pins, source and axiom checks, and reproduction command. [Verification](verification.md)
