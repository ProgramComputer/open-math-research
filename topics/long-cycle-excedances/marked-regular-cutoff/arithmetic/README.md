# Lean certificates for the occupation determinant arithmetic

Each generated Lean certificate gives the rational kernel and exponential
coefficient bounds, five cost ceilings, and a strictly positive margin
below the slab's principal lower bound. The fixture supplies one
boundary slab, four slabs between aspects three and four, fourteen
slabs for cutoffs at least 250, and 127 high-angle slabs at smaller
sizes. Each row has a certificate of type `SlabCertificate slab`.
[Arithmetic definitions and readout](OccupationCertificate.lean) ·
[Original-row analytic input](https://github.com/ProgramComputer/open-math-research/pull/413)

The driver uses [the reviewed result fixture](https://github.com/ProgramComputer/open-math-research/blob/b78513fc3ea36310093c02ada56cc88964b15303/topics/long-cycle-excedances/marked-regular-cutoff/occupancy-results.json)
at `b78513fc3ea36310093c02ada56cc88964b15303`. Its SHA-256 is
`00befd96e78f74f1abbafcb8d3001faca30919b19fd869654fd92ebd4fff3e3d`.
The generator emits the linear and Euler coefficients for each positive
odd center. The Lean proof checks their inequalities on the integer
grid of scale $10^{10}$ and computes the cost inequalities over rational
numbers. Each proof uses kernel reduction. The five cost ceilings and
the positive final margin are checked independently of the generator's
output claims.

The original-row coefficient comparison and the interlacing conclusion
are separate from this arithmetic. The hosted check first covers fixture
rows 0 through 18, followed by the high-angle rows.

## Reproduction

Use Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib
at `0df444a360eaa60ab8c11dca51a86af692955474`. The driver obtains the
authenticated common-pin dependency manifest. Its output includes a
source hash and axiom report for each module and the bundled kernel
replay exit status.

~~~sh
git fetch --no-tags origin b78513fc3ea36310093c02ada56cc88964b15303
driver=topics/long-cycle-excedances/marked-regular-cutoff/arithmetic/check.py
python3 -Bu "$driver" /tmp/occupation-boundary --start 0 --stop 19
python3 -Bu "$driver" /tmp/occupation-high-angle --start 19 --stop 146
~~~
