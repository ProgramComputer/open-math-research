# Consecutive interlacing in two intermediate wide ranges

Let $n\ge1000$, $k\ge8$, with $n\ge100k$ or with $k\ge100$ and $n\ge48k$. The original strict-excedance enumerators for permutations of sizes $n$ and $n+1$ with minimum cycle length $k$ have simple negative roots in strict interlacing order after removal of their common simple zero. The original rows weakly interlace. Lean checks this theorem on the research pin. The all-cutoff result retains partial Lean coverage. [Formal statement](IntermediateWideOriginal.lean) · [Original all-cutoff claim](../../all-cutoffs/README.md)

For $n\ge10000$, the large-size theorem applies. For $1000\le n\lt 10000$, the signed exterior zeros lie below the fractional angular sample. When $k\ge100$, the aspect-48 estimate supplies the centered rows. At smaller cutoffs the aspect-100 circle and residue estimates supply the two Fourier bounds at the same original row. The phase comparison checks the successor at size $n+1$. [Signed exterior](../../aspect-20/high-exterior/README.md) · [Centered estimates](../intermediate-cauchy/README.md) · [Join with middle roots](../fourier-wide-interlacing/medium-wide-middle.md)

Exactly 711,772 pairs have $1000\le n\lt 10000$ in these two ranges. The cutoff split at 100 counts 427,500 and 284,272 respectively. They all have $8\le k\lt 1000$ and $n\gt20k$, so they lie outside every middle band excluded by the cutoff-1000 criterion. Combining the two verified statements thus leaves 7,292,379 pairs in that sufficient set. Further separately checked cases may lie inside it. The following count uses only integer endpoints. [Cutoff-1000 theorem and finite equivalence](https://github.com/ProgramComputer/open-math-research/pull/384)

```python
small = sum(max(0, 10000 - max(1000, 100*k)) for k in range(8, 100))
large = sum(max(0, 10000 - max(1000, 48*k)) for k in range(100, 1000))
assert (small, large, 8004151 - small - large) == (427500, 284272, 7292379)
```

## Verification

The Linux build at `6c35c7209a78fc8898497ba83820c2609c8d9c67` used Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and supplying permutation source `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. A local reconstruction matched the 337 staged repository inputs. The bundled checker replayed five modules. All seven audited declarations used only standard Lean axioms. The raw log in artifact `15644069773` has SHA-256 `c8ae70eaa81b82cbb0413dbd1d64383c1e6a53e31b87cf0a5b0da9a3d798f81f`. An independent agent-assisted reviewer checked the original-row case split and pair count. The integration build at `8d028edacc5e8f85c56df9f3752e653f11735345` passed on the updated residue and boundary sources. A separate reconstruction matched all 337 staged compiler inputs. This run replayed five modules and audited eight endpoint declarations. Its uncompressed log in artifact `15646279350` has SHA-256 `72361858bc56536575ceb001f1b74104cae7791f7f035b908dd7ec1a3e411ac8`. [Completed build](https://github.com/ProgramComputer/open-math-research/actions/runs/46947696720) · [Independent scope review](https://github.com/ProgramComputer/open-math-research/pull/392#pullrequestreview-6156766932) · [Integration build](https://github.com/ProgramComputer/open-math-research/actions/runs/46953969901)

```sh
python3 -Bu topics/long-cycle-excedances/lean/intermediate-wide-interlacing/check.py /tmp/long-cycle-intermediate-wide
```
