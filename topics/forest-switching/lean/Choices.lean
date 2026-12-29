import Tree

namespace Forest
open Node

/-- The state after the first service and the one after seven services
only differ in the number waiting at A. Both decisions leave C. -/
theorem opposite (π : State → Node) (f : follows π start winner) : ¬ upward π := by
  simp only [winner,start,serve,follows] at f
  have large : π ⟨3,0,2,some C⟩ = B := f.2.1
  have small : π ⟨1,0,2,some C⟩ = A := f.2.2.2.2.2.2.2.1
  intro h
  have eq := h ⟨1,0,2,some C⟩ ⟨3,0,2,some C⟩ A rfl (by decide)
    (by decide) (by decide) (by intro i hi; cases i; exact (hi rfl).elim; rfl; rfl) small
  exact Node.noConfusion (large.symm.trans eq)

end Forest
