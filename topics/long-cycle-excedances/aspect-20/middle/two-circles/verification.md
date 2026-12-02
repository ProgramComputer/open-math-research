# Original interlacing at intermediate sizes and aspect at least twenty

Lean checks strict consecutive interlacing of the negative roots of the
literal quotient rows at old size $n$ and next size $n+1$. Their cutoff is
the same $k$, the lower quotient degree is $n-2$, and the original rows
weakly interlace. The domain is $1000\le n\lt 10000$, $k\ge8$ and $20k\le n$.
[Checked theorem](OriginalIntermediateTwoCircleInterlacing.lean)

The proof selects a common circle using the [actual amplitude budget](RationalAmplitudeActual.lean)
on each continuous height interval. The [pointwise trace estimate](verification-pointwise.md)
uses the original permutation numerator and cancels its principal norm.
It supplies the two boundary terms for the checked centered-row and exterior
root transfer. [Scope review](https://github.com/ProgramComputer/open-math-research/pull/406)

## Reproduction and audit

The [hosted run](https://github.com/ProgramComputer/open-math-research/actions/runs/46968257643)
used source commit `b90dbdded5e4d868a0bcf9a4a2a2f11beb9e6d77`, Lean 4.33.1
at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474`. The common pin supplies the
long-cycle imports from `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`.

The run checked 306 tracked modules and rebuilt 328 generated modules
for the 104 height intervals and 57 cutoff groups. The six bundled
kernel replays include the generated union of the height intervals and the
unconditional original root-list endpoint. All nine audited declarations
used only `propext`, `Classical.choice`, and `Quot.sound`. A separate
agent-assisted audit matched the 306 source and staged hashes and checked
the eleven frozen import names, all generated module names and counts,
the six replay exits, and the nine axiom reports.

The [archived run log](https://github.com/ProgramComputer/open-math-research/actions/runs/46968257643/artifacts/15655054910)
has SHA-256 `7c25e3bb7f15a572650a2d005744fffe0fa57b098a292770c1cc67c3291ffba6`.
The archive digest is
`0cf66b9e8a327618e84af7796a75260c7c1d75fc28c1fb230c112d8e3c2f22d5`.

```sh
python3 -B topics/long-cycle-excedances/aspect-20/middle/two-circles/check-original.py --plan
python3 -Bu topics/long-cycle-excedances/aspect-20/middle/two-circles/check-original.py /tmp/lean-original-intermediate
```
