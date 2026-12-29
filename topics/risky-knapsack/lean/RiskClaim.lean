import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Complex.Exponential

/-! Barak and Talgam-Cohen, arXiv 2602.24042v2, Remark 2, printed page 11.
Policies may choose any remaining item after each observed size. The law
of an untried item is always its original law, by independence. -/

noncomputable section
open MeasureTheory
namespace Risky

structure Game (n : ℕ) where
  value : Fin n → ℝ
  val_nonneg : ∀ i, 0 ≤ value i
  law : Fin n → Measure ℝ
  prob : ∀ i, IsProbabilityMeasure (law i)
  size_nonneg : ∀ i, ∀ᵐ s ∂law i, 0 ≤ s

namespace Game
variable {n : ℕ} (G : Game n)

instance law_probability (i : Fin n) : IsProbabilityMeasure (G.law i) := G.prob i

def chance (i : Fin n) : ℝ :=
  ∫ s, (if s ≤ 1 then (1:ℝ) else 0) ∂G.law i

def cost (i : Fin n) : ℝ := ∫ s, min s 1 ∂G.law i

def reward (b : Fin n → ℝ) : ℝ := ∑ i, G.value i * b i

def gain (x : Fin n → ℝ) : ℝ := ∑ i, (G.value i * G.chance i) * x i

def budget (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∑ i, G.cost i * x i) ≤ 1

/-- At a successful stop exactly the complement of the untried set
is retained. At an insertion each size has its own continuation, and
overflow retains nothing. The coordinates are retention probabilities. -/
inductive Outcome (G : Game n) : Finset (Fin n) → ℝ → (Fin n → ℝ) → Prop
  | stop (A) (r) : Outcome G A r (fun j => if j ∈ A then 0 else 1)
  | take (A : Finset (Fin n)) (r : ℝ) (i : Fin n) (hi : i ∈ A)
      (b : ℝ → Fin n → ℝ)
      (integrable : ∀ j, Integrable (fun s => b s j) (G.law i))
      (over : ∀ s, r < s → b s = 0)
      (child : ∀ s, 0 ≤ s → s ≤ r → Outcome G (A.erase i) (r-s) (b s)) :
      Outcome G A r (fun j => ∫ s, b s j ∂G.law i)

end Game

/-- A feasible solution at unit capacity witnessing both approximation bounds. -/
def Claim : Prop :=
  ∀ (n : ℕ) (G : Game n) b, G.Outcome Finset.univ 1 b →
    ∃ x, G.budget x ∧ G.reward b ≤ (1+Real.exp (-1))*G.gain x ∧
      G.reward b ≤ (3/2)*G.gain x

end Risky
end
