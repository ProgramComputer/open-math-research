# Two terminal stars in a minimal failure of Tuza’s inequality

**Supporting theorem.** Suppose a finite simple graph violates [Tuza’s triangle packing–covering inequality](https://link.springer.com/article/10.1007/BF01787705#Abs1) but every proper edge subset satisfies it. Fix any triangle $uvx$. Delete $uv$, obtaining $H$. There are maximum packings in $H$ using just $ux$ of the pair $ux,vx$, and others using just $vx$. Changing from a maximum packing of the first kind to any maximum packing that omits $ux$ changes at least four edge-use indicators in the two stars at $u,v$ together.

**Formal verification of this condition is 🟩 Full · Lean 4.37.1.** The theorem is conditional. It neither constructs nor rules out a counterexample. The general conjecture remains open.

[Proof and remaining question](proof.md) · [Statement](lean/StarQuestion.lean) · [Lean theorem](lean/StarFinish.lean) · [Verification record and commands](verification.md) · [Independent blind review](blind-review.md) · [Issue #343](https://github.com/ProgramComputer/open-math-research/issues/343)
