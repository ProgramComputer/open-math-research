# Independent review of the cubic Newton theorem and replay

**Pass, 1 January 2027.** This agent-assisted review found full Lean
coverage of the disproof of the proposed multivariate extension of (49).
I checked the sources and hosted verification evidence. I did not run a
second build or replay. The CI artifact contains the logs and summary.
It omits the raw exports.

## Statement and proof

Rubbens, Bousselmi, Hendrickx and Glineur specify global minimization in
[(CNM) and Theorem 7, p. 30](https://arxiv.org/pdf/2506.22764v1#page=30).
[Remark 16, p. 32](https://arxiv.org/pdf/2506.22764v1#page=32) proposes
using the new gradient norm in (49). The sampled cubics provide evidence
without restricting the claim. The additional lower bound on the
objective enters (50) only. The scalar theorem and the multivariate
analogue of (50) are outside this disproof.

I compared [`CubicStep.Claim`](lean/NewtonClaim.lean) with the independently
prepared source byte for byte. At $d=2$ and $M=1$, its squared remainder
bounds hold at every point for every sufficiently small displacement.
Taking square roots gives the Fréchet derivative conditions with the
specified linear maps. Testing the Hessian difference on every vector
gives the Euclidean operator norm bound. These conventions agree with
[Nesterov and Polyak, pp. 180–181, (2.1) and (2.4)](https://doi.org/10.1007/s10107-006-0706-8).

[`CubicStep.resolution`](lean/Resolution.lean) supplies all five conjuncts.
The [Taylor identities and similarity](lean/Polynomial.lean) yield the
[two derivatives](lean/Derivatives.lean) and global Hessian bound.
The model difference has three nonnegative terms. Vanishing of the first
two forces the competitor to equal $(1,0)$, the unique next point from
the origin. I independently obtained the decrease $701/2000$ and new
gradient $(-4/5,2/5)$. Raising both nonnegative quantities to the fourth
power gives $(701/2000)^4 \lt (5/12)^4(4/5)^3$. This is a strict violation
of the proposed descent bound.

## Evidence checked

I matched the job log and all seven artifact files against
[run 53156887467](https://github.com/ProgramComputer/open-math-research/actions/runs/53156887467).
The checkout `75befb77` and [PR head `485bc4db`](https://github.com/ProgramComputer/open-math-research/commit/485bc4db108c0df6dc6b7d6e599515f041fee373)
have the same Git tree. I checked the [workflow](../../.github/workflows/cubic-newton.yml),
[driver](lean/verify.sh), Lean 4.37.1 release checksum, [mathlib revision
and all eight dependency pins](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/lake-manifest.json).

* CI exported the specification before compiling the proof. All
  47,109,947 bytes matched the beginning of the solution export.
  The [type check](../../shared/lean/release-4.37.1/check.py) separately
  required the theorem's type expression to be the constant
  `CubicStep.Claim` and its definition to be reachable from the proof.
* All 12,171 declarations were reachable. The export audit and
  `#print axioms` agreed on exactly `propext`, `Classical.choice` and
  `Quot.sound`. The solution export SHA-256 was
  `d1c724e2e98a78e8e1f03ccabf42da4d913f28a292c07ff57436285ce73a2067`.
* Lean accepted that export. The [bundled Nanoda kernel](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/CMakeLists.txt#L1075-L1085)
  checked 12,171 declarations without errors under the
  [restricted axiom policy](../../shared/lean/release-4.37.1/nanoda.json).
  Lean4Lean reported 11,207 additions. Its [replay routine](https://github.com/Kha/lean4lean/blob/456abe5015fc8f54ea595561fc39523d7733c93f/Lean4Lean/Replay.lean#L188-L250)
  adds an inductive group together and checks constructors and recursors
  separately, so its count measures a different unit.
