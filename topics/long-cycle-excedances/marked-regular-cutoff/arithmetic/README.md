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
output claims. For the high-angle and supplemental batches Lean first
checks the rounded radial values once per length and pole modulus,
then reuses the checked table at different distinguished poles.
[Shared radial lookup proof](OccupationFastArithmetic.lean)

The original-row coefficient comparison and the interlacing conclusion
are separate from this arithmetic. The pull-request check runs the five
boundary and aspect-three-to-four rows. Hosted batches preserve the
proof objects for the high-angle and adaptive-cutoff rows.

## Exact slab selection

The generated selectors find a certified slab using the exact ratio
$`n/k`$ and the cutoff. The boundary, aspect-three-to-four and
large-cutoff selectors use the first nineteen rows. For old sizes
251 through 999 and aspect four through twenty, the selector also
takes an integer lower bound for $`k\sin\theta`$ of seven below
aspect seven and five from aspect seven onward. Its finite check
covers the cutoff intervals of all sixteen integer aspect slabs.
[Generic dispatch and geometry](OccupationDispatch.lean)

A [separate cutoff-200 fixture](https://github.com/ProgramComputer/open-math-research/blob/a4f16eef6759df4fecfc59434b1efc759f59f5d9/topics/long-cycle-excedances/marked-regular-cutoff/occupancy-200-results.json)
adds nine consecutive aspect intervals from six to fifteen. Only the
additional rows use IDs 146 through 154. The fixture SHA-256 is
`f4e2b69a188cd0b86c5f5aa8f356db4b6d4d06151647eb5cac8e8b94e9744d6d`.
Their generated selector is `cutoff_200_certificate`. [Independent scalar review](supplemental-review.md)

The [adaptive-cutoff fixture](https://github.com/ProgramComputer/open-math-research/blob/589dd310dce74697d7c21e52963a53de6cbd9d9f/topics/long-cycle-excedances/marked-regular-cutoff/occupancy-adaptive-results.json)
supplies rows 155 through 168 for aspect intervals from four to eighteen.
Its SHA-256 is `2d404e0c8c0a5ea4527b77fee01e36ea0a6aa3730a7aacb522f7be96ff5f2b27`.
The split check verifies the linear coefficients, recurrence and five
costs separately at each distinguished pole. It then verifies their sum.
[Split arithmetic proof](OccupationSplitArithmetic.lean)

The [physical-angle fixture](https://github.com/ProgramComputer/open-math-research/blob/7f6cf17a76bb372823b97217b023896cfed1f12d/topics/long-cycle-excedances/marked-regular-cutoff/occupancy-physical-results.json)
supplies rows 169 through 186 for aspects from four to thirteen.
Its SHA-256 is `18b0876a3df498d28fd81e9f98024e48ee32abc63c7b7a6193948c17abc6b0eb`.
Each row states a rational angle bound `angle`. The generated proof
checks the slab geometry, including `0 < angle` and the condition
`angle ≤ minAngle ∨ angle^2 * upper ≤ load * minCutoff`. The
original-row transfer supplies the actual angle and load hypotheses.

The [higher-size physical fixture](occupancy-physical-higher-results.json)
supplies IDs 187 through 189 for the aspect intervals $[15,16]$,
$[16,17]$ and $[17,18]$. Their cutoff floors are 63, 59 and 56.
All three use radial load 2. Their physical angle bounds are 3,
$25/8$ and $25/8$. The exact margins in millionths are 26,393,
48,636 and 15,056. The independent dyadic convolution gives
26,469, 48,706 and 15,122 millionths. The reified split heads and
tail reproduce all fifteen recorded cost ceilings.

The [upper-size physical fixture](occupancy-physical-upper-results.json)
supplies IDs 190 through 192. Its row for aspect interval $[16,17]$
uses cutoff floor 176, load $6/5$ and angle bound $61/16$.
The two rows for $[17,18]$ use cutoff floor 167 and load-angle pairs
$(6/5,31/8)$ and $(544/363,55/16)$. Their exact margins are
9,967, 4,815 and 25,629 millionths. Independent dyadic convolution
gives 10,009, 4,848 and 25,629 millionths. All fifteen split head and
tail ceilings match the fixture.

## Verification receipts

The cached build for rows 0 through 4 completed all seven Lean compiler
and `leanchecker` replays. The audited declarations use only `propext`,
`Classical.choice` and `Quot.sound`. The replayed objects and their
source hashes are retained in archive `15667357121`, SHA-256
`3889a77c2a5b2bad41563b1786619ea854ddaf8b7ebc7b0afaeeeb1e6d96db88`.
[Hosted build and axiom report](https://github.com/ProgramComputer/open-math-research/actions/runs/46994540445)

The per-center checker compiled and replayed high-angle row 78 and its
three supporting arithmetic modules. The row and its source hash are
retained in archive `15668822017`, SHA-256
`360f7a184a0d3b7768da09f0bce21d2a3dc795c4477dd2e4704353c9569bb961`.
[Split checker replay and axiom report](https://github.com/ProgramComputer/open-math-research/actions/runs/46997070543)

All 59 cached high-angle rows 19 through 77 passed the hosted compiler
and kernel replay. All fourteen job archives were downloaded, and every
retained source and object hash was checked against its manifest and
the regenerated Lean source. [High-angle prefix replays](https://github.com/ProgramComputer/open-math-research/actions/runs/46996260924)

The split batch preserved 64 compiled and replayed objects for rows
78 through 145. Four shards reached the hosted time limit after
archiving three rows each. The missing rows 129, 137, 141 and 145
passed individual replays. The closed selector used the original
archives and these four rows.
[Original split replays](https://github.com/ProgramComputer/open-math-research/actions/runs/46998598210) ·
[Row 129](https://github.com/ProgramComputer/open-math-research/actions/runs/47009683195) ·
[Row 137](https://github.com/ProgramComputer/open-math-research/actions/runs/47011218942) ·
[Rows 141 and 145](https://github.com/ProgramComputer/open-math-research/actions/runs/47010387604)

The resulting `high_angle_certificate` compiled and replayed with the
three standard axioms. Its source SHA-256 is
`6a9a951f59b88c7aadf399ceb32d4ee3cf0163fe42084db8190e7f97bb9390c6`.
All 132 retained modules, comprising the 127 slabs, four shared
modules and the selector, matched their recorded source and object
hashes. Bundle `15674644666` has SHA-256
`713d46ed035c4e66e47a962fabaa62a3d1174ec3b4d9713cf30f92bb083fbca7`.
[Closed selector build and replay](https://github.com/ProgramComputer/open-math-research/actions/runs/47014844264)

The generated source for adaptive row 155 has SHA-256
`29359ffd4bd738a3ce09c4da447372dd6a307209855192ee70b739d308603b07`.
Its local compiler and kernel replay completed with the same three
axioms. Every hosted adaptive module, `Row155.certificate` through
`Row168.certificate`, passed with the same allowed axioms. The
fourteen jobs completed 56 arithmetic replays, including the shared
dependencies in each job. Every retained source reproduced byte for
byte and every object matched its archived hash.
[Hosted compiles, axiom reports and objects](https://github.com/ProgramComputer/open-math-research/actions/runs/46998311358)

The closed arithmetic selector `adaptive_occupation_certificate` also
compiled and replayed against all fourteen authenticated objects with
the same pins and axiom set. Its source SHA-256 is
`e55f452b815631d4d09ae6c073ffda8af2ada1362efb5041b52cb35b7f906e71`.
With the supplying object directory on `LEAN_PATH`, the commands are
`lake env lean -DwarningAsError=true --root="$selector" -o "$selector/OccupationAdaptiveRanges.olean" "$selector/OccupationAdaptiveRanges.lean"`
and `lake env leanchecker --verbose OccupationAdaptiveRanges`.
[Checked selector at the source commit](https://github.com/ProgramComputer/open-math-research/blob/589dd310dce74697d7c21e52963a53de6cbd9d9f/topics/long-cycle-excedances/marked-regular-cutoff/OccupationAdaptiveRanges.lean)

The physical-angle reification reproduced all five ceilings and the
exact margin of each of the eighteen input rows. All eighteen hosted
jobs completed, with 72 module replays. Their retained sources and
objects match the regenerated files and checked hashes.
[Physical-angle compiler and replay reports](https://github.com/ProgramComputer/open-math-research/actions/runs/47002183926)

All three higher-size certificates `Row187.certificate` through
`Row189.certificate` compiled and replayed in twelve module checks.
The retained Lean sources reproduced byte for byte. Their compiled
objects matched the archived hashes.
[Higher-size compiler and replay reports](https://github.com/ProgramComputer/open-math-research/actions/runs/47006946736)

All three upper-size certificates `Row190.certificate` through
`Row192.certificate` compiled and replayed in twelve module checks.
Their sources and objects matched the regenerated files and hashes.
[Upper-size compiler and replay reports](https://github.com/ProgramComputer/open-math-research/actions/runs/47010602700)

An independent agent-assisted review at
`e09a96f04f6d1130171ab2c372572cb9d3d21579` compared the sixteen
distinguished centers, five coordinates, unchanged tail vector and
fold order with the shared-cost checker. It also checked the cache
columns and separately reconstructed all five ceilings and the exact
millionth margin for original rows 0, 2, 5, 18, 19, 71 and 145, all
nine cutoff-200 rows and all fourteen adaptive rows.
[Independent replay script](review_split.py)

## Reproduction

Use Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib
at `0df444a360eaa60ab8c11dca51a86af692955474`. The driver obtains the
authenticated common-pin dependency manifest. Its output includes a
source hash and axiom report for each module and the bundled kernel
replay exit status.

~~~sh
git fetch --no-tags origin b78513fc3ea36310093c02ada56cc88964b15303
driver=topics/long-cycle-excedances/marked-regular-cutoff/arithmetic/check.py
python3 -Bu "$driver" /tmp/occupation-boundary --start 0 --stop 19 --dispatch whole
python3 -Bu "$driver" /tmp/occupation-high-angle --start 19 --stop 146 --cached --split-from 78 --dispatch high
git fetch --no-tags origin a4f16eef6759df4fecfc59434b1efc759f59f5d9
python3 -Bu "$driver" /tmp/occupation-200 --start 146 --stop 155 --cached --dispatch cutoff200
git fetch --no-tags origin 589dd310dce74697d7c21e52963a53de6cbd9d9f
python3 -Bu "$driver" /tmp/occupation-adaptive --start 155 --stop 169 --split --retain /tmp/occupation-adaptive-objects
git fetch --no-tags origin 7f6cf17a76bb372823b97217b023896cfed1f12d
python3 -Bu "$driver" /tmp/occupation-physical --start 169 --stop 187 --split --retain /tmp/occupation-physical-objects
python3 -Bu "$driver" /tmp/occupation-physical-higher --start 187 --stop 190 --split --retain /tmp/occupation-physical-higher-objects
python3 -Bu "$driver" /tmp/occupation-physical-upper --start 190 --stop 193 --split --retain /tmp/occupation-physical-upper-objects
python3 -B topics/long-cycle-excedances/marked-regular-cutoff/arithmetic/review_split.py
~~~
