import Triples

namespace TargetDate

variable {s u : State} {a b δ d t m : ℕ} {r : ℝ}

/-- At most one carry-over date. The indicator e is the cost
of starting that date, zero once a filler has reserved it. -/
def Carry (s : State) (b : ℕ) (r : ℝ) (e : ℕ) : Prop :=
  (∀ d, b+1 < d → s d = []) ∧ (s (b+1)).sum ≤ r/4 ∧
    ((s (b+1) = [] ∧ e = 1) ∨ (s (b+1) ≠ [] ∧ e = 0))

theorem nextO {e : ℕ} (p : Bounds a b δ r) (h : Carry s b r e) (k : Sparse s m) :
    Sparse (offline s b δ r) (m+e+1) ∧ Carry (offline s b δ r) (b+δ-2) (4*r) 0 := by
  obtain ⟨g,l,hp,hk⟩ := p
  have hn := h.2.1
  have f : Sparse (put s (b+1) (r/2)) (m+e) := by
    rcases h.2.2 with ⟨empty,rfl⟩|⟨used,rfl⟩
    · exact k.new empty (by linarith)
    exact k.used used (by linarith)
  have ne : b+δ-1 ≠ b+1 := by omega
  have z : put s (b+1) (r/2) (b+δ-1) = [] := by
    rw [away _ _ ne]
    exact h.1 _ (by omega)
  have u := f.new z (show 3*r/4 ≤ 1 by linarith)
  constructor
  · apply u.used
    · rw [away _ _ ne.symm,atPut];simp
    rw [away _ _ ne.symm,atPut,List.sum_cons];linarith
  refine ⟨?_,?_⟩
  · intro t ht
    have k₁ : t ≠ b+1 := by omega
    have k₂ : t ≠ b+δ-1 := by omega
    unfold offline
    rw [away _ _ k₁,away _ _ k₂,away _ _ k₁]
    exact h.1 _ (by omega)
  unfold offline
  rw [show b+δ-2+1 = b+δ-1 by omega,away _ _ ne,atPut,z,List.sum_cons,List.sum_nil]
  exact ⟨by linarith,Or.inr ⟨by simp,rfl⟩⟩

end TargetDate
