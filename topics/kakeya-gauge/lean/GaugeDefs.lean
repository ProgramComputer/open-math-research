import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

noncomputable section
namespace Needle

def wide (d : ℝ) : ℝ :=
  d ^ 2 * (1 + Real.log (1 / d)) * (1 + Real.log (1 + Real.log (1 / d)))

def Fits (p c : ℝ × ℝ) (d : ℝ) : Prop :=
  |p.1 - c.1| ≤ d / 4 ∧ |p.2 - c.2| ≤ d / 4

def Cheap (E : Set (ℝ × ℝ)) (δ C : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ × ℝ) (d : ι → ℝ),
    (∀ i, 0 < d i ∧ d i ≤ δ ∧ d i ≤ 1) ∧
    (∀ p ∈ E, ∃ i, Fits p (c i) (d i)) ∧
    (∑ i, wide (d i)) ≤ C

def Tracks (E : Set (ℝ × ℝ)) : Prop :=
  ∀ m : ℝ, |m| ≤ 1 → ∃ b : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, (x, m * x + b) ∈ E

def Slab (E : Set (ℝ × ℝ)) (u a : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ E ∧ p.1 ∈ Set.Icc u (u + a)}

end Needle

namespace Needle

theorem grid (x u a : ℝ) (n : ℕ) (hn : 0 < n) (_ha : 0 < a)
    (hx : x ∈ Set.Icc u (u + n * a)) :
    ∃ j : Fin n, x ∈ Set.Icc (u + j.val*a) (u + j.val*a + a) := by
  obtain ⟨hl, hr⟩ := hx
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : u + n * a ≤ x
    · refine ⟨⟨n, by omega⟩, h, ?_⟩
      push_cast at hr
      change x ≤ u + (n : ℝ) * a + a
      linarith
    · have hn' : 0 < n := Nat.pos_of_ne_zero (by
        rintro rfl
        simp [hl] at h)
      obtain ⟨j, hj⟩ := ih hn' (le_of_not_ge h)
      exact ⟨j.castSucc, hj⟩

end Needle
