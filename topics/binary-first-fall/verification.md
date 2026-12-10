# Verification of first fall sharpness

The [statement](lean/KWGraded.lean) uses filtered representatives of the graded multiplication map and the trivial syzygy module. The [proof](lean/KWProof.lean) gives the least degree. The [quadratic resultant](lean/Corner.lean) is defined by the division-free Poisson expansion. The [recursive identity](lean/CornerResultant.lean) and [substitution](lean/KWBridge.lean) check its normalization and input interpretation. No separate Sylvester determinant implementation is assumed.

The [blind agent-assisted review](review.md) checked the mathematics and the formal scope. Stable release build and independent replay pending.
