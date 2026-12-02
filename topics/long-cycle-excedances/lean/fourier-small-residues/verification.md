# Enclosed-residue verification for cutoffs eight through ninety-nine

The pinned build checked `RepositoryQuotientAudit.original_small_cutoff_minor_sums` on commit `79ad045c8e981d9e0a3eb913a2118a3fb84cb5c7`. It bounds both sums on any finite set of positive nonprincipal poles enclosed by the selected radius. It uses the original permutation generating numerator, $8\le k\le99$, $n\ge10000$, $s\ge0$ and the angular entrance inequality. The associated pointwise estimate and the weighted and unweighted budgets were also replayed. [Exact statement](RepositorySmallMinorSums.lean) · [Pointwise estimate](RepositorySmallCutoffResidues.lean) · [Hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46032358588)

The run used Linux Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and Bowen Zuo’s supplying release at `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. The audit compared all 39 repository compiler inputs with the tested Git sources and matched eleven upstream hash entries to the previously audited supplying sources. The bundled checker replayed 23 modules. All 73 named transitive axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. The downloaded report archive matched its GitHub SHA-256 digest `31c348fd7e48c4b5cfc29f89cf1cedfb33ac69be9a8ce923f520b378b09f44c6`. [Independent mathematical review](review.md)

From the repository root, run the driver with the pinned Linux compiler and a fresh build directory.

~~~sh
python3 -Bu topics/long-cycle-excedances/lean/fourier-small-residues/check.py /tmp/original-small-residues
~~~

Intermediate replays identified simplification differences in the geometry, exact radius identity and the equality between the two definitions of the principal pole. The final run checked the original bounds with these steps explicit. Transfer to ordered roots uses separate boundary and phase estimates.

## Aspect-ratio extension

`RepositoryQuotientAudit.original_small_cutoff_minor_sums_of_aspect` gives the same normalized old-row and signed successor sums when $100k\le n$, $8\le k\le99$, and the original radius and sine hypotheses hold. The proof uses the actual row exponent $n+1$ in the normalized sum. It calls the original tilt theorem through the finite log-numerator chord estimates. [Exact statement](RepositorySmallMinorSums.lean)

The extended proof was checked from source commit `639472d603a8928ec98dbba95603c29ac67ad3ca` by the build command above with Lean 4.33.1 and the same toolchain, mathlib and upstream source pins. The report records 39 repository compiler inputs, 23 bundled `leanchecker` replays and 98 named axiom reports. All 39 input digests match the source commit. The terminal theorem uses `propext`, `Classical.choice` and `Quot.sound`. [Hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46937665001)

Artifact `15639341810` has archive SHA-256 `c71caac5d23314ccf640d734f542646a0e514376e7e9af86cbd8b1194bfee4a9`. The log SHA-256 is `8fff0d1b4f09907d1e9c86f6074d94f426f21b3a8d49a894e0aebd7dbeb4961e`.
