# Large-aspect interlacing of the original excedance rows

Let $E_{n,k}(t)$ count permutations of $n$ with all cycle lengths at least $k$, by strict excedance count. For $n\ge10000$, $k\ge8$ and $48k\le n$, Lean 4 proves that $E_{n,k}(t)/t$ and $E_{n+1,k}(t)/t$ have complete, strictly interlacing lists of simple negative roots. The two original polynomials weakly interlace after reinserting their common simple zero. This is a sector of the all-size conjecture.

[Written Fourier-contour proof](../../fourier-circle/README.md) · [Lean theorem](RepositoryWideInterlacing.lean) · [Verification record](verification.md)

The [conditional transfer](RepositoryWideRootTransfer.lean) has passed compilation and kernel replay on the research pin. It takes the centered old-row and successor estimates as an explicit premise. The final theorem instantiates that premise using [the centered-row estimates at every cutoff at least eight](../fourier-all-wide-centered/RepositoryAllWideCenteredRows.lean). The unconditional combination compiled and replayed on Lean 4.33.1 with only the standard axioms.

The [fractional middle join from size 1,000](medium-wide-middle.md) also combines supplied exterior witnesses with an original centered-row estimate.
