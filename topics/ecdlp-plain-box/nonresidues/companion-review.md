# Independent review addendum for the short-interval Lean companion

The companion resolves the attainment gap recorded in the original review. All three companion declarations have the exact independently specified endpoint types. The conclusion about Kaarelson’s plain-box problem is unchanged. These are results about admissible abscissas and a restricted integer root placement. They do not establish a positive fraction of targets with generic decompositions.

## Paper and Lean source comparison

| Companion theorem | Independent reference statement | Judgment |
| --- | --- | --- |
| `ShortInterval.referenceNonempty` | `BlindIntervalReference.nonemptinessObstruction` | Exact. The proof transfers nonsingularity across the factor $-16$, identifies nonempty filtered intervals with the required affine witnesses, and translates `IsSquare` to the square equation. It uses `necessary_all`, so the endpoint has no $M+1<p$ hypothesis. |
| `ShortInterval.referenceDensity` | `BlindIntervalReference.upperBoundForSomeModel` | Exact. The proof identifies both filtered finite sets and transfers the same discriminant condition. It concludes the existence of one model with the claimed upper bound on distinct admissible abscissas under $M+1<p$. |
| `ShortInterval.referenceSharp` | `BlindIntervalReference.sharpUnsignedFactorBound` | Exact. The `IsLeast` proof establishes both feasibility at $M$ and a lower bound for every admissible factor bound. |

For attainment, `referenceSharp` provides the integer witnesses $r=\lfloor X/2\rfloor$ and $s=X+1-r$, proves the required placement, and checks the absolute values of all three factors for every $x\in[1,X]$. For the lower bound it tests the $x+s$ factor at $x=X$, which belongs to the interval because $X>0$. The placement conditions imply $2s\ge X+2$, so $X+s\ge M$. This is the same restricted optimum established on paper. The Lean statement makes no assertion about other root placements or other models.

## Local and hosted checks

I compared the Lean sources locally and used `git hash-object` to match the packet’s `Proof.lean`, `Reference.lean`, and `Companion.lean` byte for byte to `ShortInterval.lean`, `ShortReference.lean`, and `ShortSolution.lean`, respectively, at the hosted commit `27ed065b2e5a1466938d850877a933c4f93c5c44`. The original report’s local native Lean 4.33.1 replay covered the original proof and independent specification. I did not repeat the companion build locally or start a new hosted run.

I inspected the successful hosted job and its comparator. The comparator checked that each exported theorem’s type was exactly the corresponding independent specification constant and that all three definitions were present. The build used Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The official Lean checker accepted the export, and the independent Rust Nanoda replay checked 15,709 declarations without errors. All three endpoint axiom reports listed `propext`, `Classical.choice`, and `Quot.sound`. [Hosted build, export comparison, and kernel replay](https://github.com/ProgramComputer/open-math-research/actions/runs/48789172978/job/149997360234).
