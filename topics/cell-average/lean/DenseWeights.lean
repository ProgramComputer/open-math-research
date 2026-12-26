import Cubature
noncomputable section
namespace CellAverage
variable {k : ℕ} {θ : ℝ}

def ApproxRules (n : ℕ) (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u : ℝ, -1 ≤ u ∧ u ≤ 1 ∧ |u-θ| < ε ∧ HasRule n u

theorem approximate_open (lo : -1 ≤ θ) (hi : θ ≤ 1)
    (h : ∀ u : ℝ, -1 < u → u < 1 → u ≠ 0 → HasRule (k/2) u) :
    ApproxRules (k/2) θ := by
  intro ε e
  let d := min (ε/2) (1/2)
  have a : 0 < d := by unfold d; positivity
  have b : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have c : d < ε := (min_le_left _ _).trans_lt (by linarith)
  rcases lo.eq_or_lt with rfl|l
  · refine ⟨-1+d, by linarith, by linarith, ?_, h _ (by linarith) (by linarith) (by linarith)⟩
    rw [abs_lt]
    constructor <;> linarith
  rcases hi.eq_or_lt with rfl|g
  · refine ⟨1-d, by linarith, by linarith, ?_, h _ (by linarith) (by linarith) (by linarith)⟩
    rw [abs_lt]
    constructor <;> linarith
  by_cases u : θ = 0
  · subst θ
    exact ⟨d,by linarith,b.le,by simpa [abs_of_pos a] using c,h _ (by linarith) b a.ne'⟩
  · exact ⟨θ,l.le,g.le,by simpa using e,h _ l g u⟩

end CellAverage
