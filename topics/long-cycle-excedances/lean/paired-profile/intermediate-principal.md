# Principal contribution at intermediate row sizes

For an aspect interval with upper endpoint $X$, suppose $n\le Xk$, $Xk\ge10000$ and $n\sin^2\theta\ge6/5$, with $\sin\theta>0$. The existing finite-bin bound for the principal convolution applies at the actual row size $n$ under the same lower aspect condition. The principal amplitude exceeds $54/55$ when $X\le10$ and $6000/12243$ otherwise. [Original principal contribution](IntermediatePrincipal.lean)

The angular tail estimate and primitive coefficient estimates accept any truncation degree. Their angular hypotheses hold at $Xk$ because $n\sin^2\theta\le Xk\sin^2\theta$. Applying them there leaves the truncation degree, the sum through $n$, the argument $n-t$ of the permutation probability and the actual cutoff unchanged. The rounded product recurrence is an explicit hypothesis of the convolution bound. It can be supplied by the existing integer ledger. The other three error terms need their own bounds. [Convolution theorem](PrincipalBinHeadTail.lean) · [Slab estimate](RepositoryPrincipalSlab.lean)

## Lean verification

Pinned Lean 4.33.1, mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Zuo's release revision `46dc6e9cc3d768ae8b1ed41617d4b1eef9b1b554` were used. The checked commit was `4a60d9c36bf26c8d43d750d894765f27eb6bb043`. The hosted build compiled 70 modules, printed the principal convolution statement, replayed three modules with the bundled checker and audited six declarations. Both new theorems used `propext`, `Classical.choice` and `Quot.sound`. [Hosted verification](https://github.com/ProgramComputer/open-math-research/actions/runs/46910149747/job/143563045683)

From the root of that checkout, run the following with the pinned toolchain in a fresh directory.

```sh
python3 -B topics/long-cycle-excedances/lean/paired-profile/check-intermediate-principal.py --plan
python3 -Bu topics/long-cycle-excedances/lean/paired-profile/check-intermediate-principal.py /tmp/lean-intermediate-principal
```

The verification log has SHA-256 `ce7514094632ae9083a0e97f9fda6f4d93125d66c7ae3065016876ed035f6b95`. Artifact `15622101357` has SHA-256 `2fca63c867c2e5e3dc5607f242d2d22c0ffb9dec1fb1bd71d045ef3b2e20e3fa`. The original run used the inherited display name “Long-cycle virtual slab nonprincipal and regular costs”. The workflow invoked the principal driver and archived the principal log.
