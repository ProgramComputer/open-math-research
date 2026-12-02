# Verification of the original two-cycle root lists

For $251\le n<10000$, $8\le k$ and $2k\le n\le3k-2$, Lean proves that the complete quotient rows at $n$ and $n+1$ have simple negative roots in strict interlacing order, and that the original rows weakly interlace after adjoining their shared simple zero. The theorem uses the literal permutation enumerator at both sizes with the same cutoff. The determinant for the pointed rows independently applies from $n\ge192$. Among the still-relevant pairs with $k<1000$, the intermediate theorem gives 493,334 instances. The full all-cutoff result has partial Lean coverage. [Endpoint](TwoCycleOriginalInterlacing.lean) · [Source review](https://github.com/ProgramComputer/open-math-research/pull/407#pullrequestreview-6159023744)

The research build used Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and Bowen Zuo's supplier `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. The checked repository commit is `51a4fbb66a7fe47470b5eb60f7e5a9582d907ebc`. Run from its root with a fresh output directory.

~~~sh
python3 -Bu topics/long-cycle-excedances/lean/two-cycle-determinant/check.py /tmp/long-cycle-two-cycle --original
~~~

The Linux build compiled 156 repository modules. Their raw source and compiler-input SHA-256 hashes were reconstructed from the checked commit, including the four documented compatibility ports. All 156 proof sources matched the prospective integration with research. The bundled Lean checker replayed all 13 new modules. The 21 audited declarations include `RepositoryQuotientAudit.original_intermediate_two_cycle_interlacing` and report only `propext`, `Classical.choice` and `Quot.sound`. Earlier build failures came from elaborating factorial and row-scale casts. The corrected endpoint and its root-list transfer passed. This research audit used the bundled checker. [Hosted build](https://github.com/ProgramComputer/open-math-research/actions/runs/46975731307) · [Raw report](https://github.com/ProgramComputer/open-math-research/actions/runs/46975731307/artifacts/15658258892)

The artifact ZIP has SHA-256 `ece53718a1ad29fe3e3ec5ad7d8ae86b30105ac1f7cc42150c0425c2e7d14825`. Its extracted report has SHA-256 `684c0b20c11c92c4e0b31a82153990d425cc095e9076fe2655d4415912d8ab9d`.
