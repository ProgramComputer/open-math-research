# Worst Fit in online maximum resource bin packing

[Boyar et al., Conjecture 9](https://math.haifa.ac.il/lea/seminar/lazybp.pdf#page=11) and [Conjecture 12](https://imada.sdu.dk/~kslarsen/Papers/Resources/BEFKLPW06j/paper.pdf#page=14) ask whether Worst Fit has competitive ratio $3/2$. Both packings must process a common input in its given order and obey the same opening constraint.

The [specification](lean/PackingClaim.lean) compares every legal packing with every Worst Fit packing. The upper bound has no additive constant. The lower bound rules out every smaller coefficient, even with any additive constant and item sizes at most $1/2$. See [issue #986](https://github.com/ProgramComputer/open-math-research/issues/986) for scope and sources. The manuscript has passed a blind agent review. Formal scope and the proof export are under review.
