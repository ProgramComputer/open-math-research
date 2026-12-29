import DelayTable

namespace Delay
open Node

theorem forced (w : List Node) (h : feasible start w) (hw : w ≠ winner) :
    448 ≤ cost start w := by
  have r : Safe start 447 (some winner) := root
  obtain ⟨lo,eq⟩ := r w h
  apply Nat.lt_of_le_of_ne lo
  intro e
  exact hw (Option.some.inj ((eq e).resolve_left (by decide))).symm

theorem opposite (π : State → Node) (f : follows π start winner) : ¬ upward π := by
  simp only [winner,start,serve,follows] at f
  have large : π ⟨3,0,2,0,some C⟩ = B := f.2.1
  have small : π ⟨1,0,2,0,some C⟩ = A := f.2.2.2.2.2.2.2.2.2.1
  intro h
  have eq := h ⟨1,0,2,0,some C⟩ ⟨3,0,2,0,some C⟩ A rfl (by decide)
    (by decide) (by decide)
    (by intro i hi; cases i; exact (hi rfl).elim; rfl; rfl; rfl) small
  exact Node.noConfusion (large.symm.trans eq)

theorem result : Claim := by
  have h : feasible start winner := by simp [start,winner,feasible,lengthAt,serve]
  have g : cost start winner = 447 := by decide +kernel
  refine ⟨h,g,forced,?_⟩
  rintro ⟨π,w,up,hw,f,opt⟩
  by_cases e : w = winner
  · subst w
    exact opposite π f up
  · have lt : cost start winner < cost start w := g.symm ▸ forced w hw e
    exact Nat.not_le_of_lt lt (opt winner h)

end Delay
