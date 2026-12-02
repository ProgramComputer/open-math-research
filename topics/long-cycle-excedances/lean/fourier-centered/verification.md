# Verification of the centered original permutation rows

Lean 4.33.1 checked `RepositoryQuotientAudit.original_wide_centered_rows` at commit `a3bbadf3af487a3552ebacbdadcd57885645e076`. Under the angle and cutoff hypotheses in the statement, the two simultaneous estimates hold for the actual strict-excedance rows. At a zero of the old row the imaginary part of the unit principal term has magnitude greater than $99/100$, and its product with the actual successor is positive. The complete list of interlacing roots is a further deduction. [Formal statement](RepositoryFourierPairedRows.lean) · [Independent mathematical review](review.md) · [Hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46880360815)

The compiler commit is `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Mathlib is pinned to `0df444a360eaa60ab8c11dca51a86af692955474` and Bowen Zuo’s supplying release to `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. The downloaded report archive matched GitHub’s SHA-256 digest `e39653011cec801bdbd65c227226581b4dd33c5775ec8a387f603ce7f739e5b6`. The contained log has digest `3e5815568279b139b64e1a328050d2512a84c56468f31594c1349bb371ca285d`. [Run artifact](https://github.com/ProgramComputer/open-math-research/actions/runs/46880360815/artifacts/15604209917)

The source audit reconstructed all 120 repository compiler inputs across 118 distinct modules, applying eight SHA-256-matched compatibility patches with zero fuzz. The eleven upstream hashes match the previously authenticated supplying sources. The bundled Lean checker completed 86 replays, including the final theorem module. All 217 distinct declaration reports in the repository namespaces and the other 21 reports listed only `propext`, `Classical.choice` and `Quot.sound`.

An earlier build reached the original contour identity and failed to identify its integer frequency at the successor. Exposing that frequency before rewriting it as the old frequency plus one fixed the elaboration. On Linux with the pinned compiler in the executable path, run the following command from the repository root with a fresh destination directory.

~~~sh
python3 -Bu topics/long-cycle-excedances/lean/fourier-centered/check.py /tmp/original-centered
~~~
