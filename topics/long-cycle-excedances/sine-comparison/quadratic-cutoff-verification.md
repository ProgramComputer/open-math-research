# Lean verification of the quadratic cutoff bound

The theorem `OpenMathResearch.LongCycleExcedances.multiple_atom_slab_head_on_range` bounds the actual finite-pole multiple-primitive cutoff residual. The angle scale occurs twice in the coefficient bound. The smaller upper aspect determines the bin support and angular prefactor, and the supplying slab determines the lattice moment bound. The theorem `slab_zero_atom_scale` gives factors $1/2$ at upper aspect three and $73/109$ at upper aspect four for old size at least $10{,}000$ and $n\sin^2\theta\ge6/5$. Both use the upper-six slab. [Research PR #340](https://github.com/ProgramComputer/open-math-research/pull/340)

The audit used Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and the frozen upstream source `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554`. It authenticated the retained upstream object archive with SHA-256 `000f5b74d9fe3aa351b19b0db90b4ab23b1e6329cbe6f6129b355f68b285cc05`.

GitHub checked source head `a98cb0385f071b49c6461ca22ffeedf2fb681a71` at merge commit `3ce3ce68cb53d53ea08c29291b097b8ac796a61e`. All 150 compiler inputs matched both Git trees, all 150 modules passed the pinned kernel replay, and all 242 required axiom reports were present. The six added declarations use exactly `propext`, `Classical.choice` and `Quot.sound`. The report ZIP, artifact `15610400712`, matched SHA-256 `8083593b2fb8f9fc2add5fea49cc9ab3d7c24014145cee8f4ae5031ad2101350`. [Hosted audit and report](https://github.com/ProgramComputer/open-math-research/actions/runs/46884740801/job/143472790095)

The overall hosted job was canceled at its 45-minute limit. It completed every module replay and stopped during the first subsequent evaluation of the unchanged linear table. The four arithmetic executables and their repository import closure matched the successful paired-profile run for the aspect-two single-primitive estimate. Both Python checker sources matched that run, and a fresh run of the coarse-ledger generator reproduced the nine stored tables. [Successful arithmetic replay](https://github.com/ProgramComputer/open-math-research/actions/runs/46879084866/job/143453013695)

A separate native ARM64 Lean 4.33.1 build matched the actual 81-module repository import closure of `RepositoryMultipleAtom`. It compiled the final module, confirmed the same axioms, and replayed it with `leanchecker --verbose RepositoryMultipleAtom` (exit 0).

| Source | Compiler input SHA-256 |
| --- | --- |
| `ScaledMultipleBudget.lean` | `c6272fd9c945266e3896e75f8ed67afd54130533e1f4e171a60bbff76083aef2` |
| `AtomMultipleBudget.lean` | `dc8669abd188e139b5c6e7e3471bd69962753c68d43d10a13b84ce18cd80215e` |
| `AtomMultipleCost.lean` | `3c6cb80e0c53f7ecb1ee6176e86b405bbac7585c4686e19a71d39d1820a71dad` |
| `AtomWindowAggregate.lean` | `b2281bee6226ca2469ecc03d4fecda24cc04813fe0992c71a4a3cbf0e9ac6f3d` |
| `RepositoryMultipleAtom.lean` | `896d43b70ebdbf936282ea9aae73e5f31e5e706586e43328f7c0e00f4c1a77d9` |

With pinned Lean on PATH, run from the repository root with a fresh output directory.

```sh
python3 -Bu topics/long-cycle-excedances/lean/paired-profile/check.py "$RUNNER_TEMP/quadratic-cutoff"
```
