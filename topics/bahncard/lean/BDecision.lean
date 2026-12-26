import BPaper

/-! Original strict failure events, and the converse for arbitrary global laws. -/
noncomputable section
namespace Card

/-- A continuation beyond the first boundary on a nontrivial interval.
It is continuous and follows the differential equations but need not be a CDF. -/
def Continues (m : Market) (l : ℝ) (f : Fn) (r : ℝ) (g : Fn) (t : ℝ) : Prop :=
  r < t ∧ (∀ y, y ≤ r → g y = f y) ∧
  (∀ y, r ≤ y → y ≤ t → ContinuousAtR g y) ∧
  (∀ y, r ≤ y → y < t → SystemAt m l g y)

def DecisionClaim : Prop :=
  PaperClaim ∧ ∀ m : Market, ∃ x, Interior x ∧
    (∀ C, 0 < C → Best m C (ratio m x)) ∧
    (∀ l, Interior l → ((∃ f, Law f ∧ ∀ t, 0 ≤ t → SystemAt m l f t) ↔ l = x)) ∧
    ∀ l, Interior l → ∀ f r, Shot m l f r → ∀ g t, Continues m l f r g t →
      (x < l → ∃ y, r < y ∧ y < t ∧ 1 < g y) ∧
      (l < x → ∃ y, r < y ∧ y < t ∧ g y < g r)

end Card
