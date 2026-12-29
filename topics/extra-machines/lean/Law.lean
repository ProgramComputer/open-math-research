import Blocks

/-! Only finite subadditivity and a single threshold inequality are used.
The final step derives these facts from the outer measure and integral. -/
noncomputable section
namespace Extra
variable (Ω : Type)

structure Law where
  p : Set Ω → ℝ
  empty : p ∅ = 0
  full : p Set.univ = 1
  mono : ∀ {s t}, s ⊆ t → p s ≤ p t
  union : ∀ s t, p (s ∪ t) ≤ p s + p t

def Threshold {m n : ℕ} (A : Ω → Policy m n) (L : Law Ω) (cost : Input → ℝ) :=
  ∀ x : Input, x.legal n → ∀ s : Set Ω, ∀ c : ℝ, 0 ≤ c →
    (∀ w ∈ s, base x + c ≤ x.total ((A w).run x)) →
    base x + c * L.p s ≤ cost x

end Extra
end
