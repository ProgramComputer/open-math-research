import Equalizer

noncomputable section
open Finset
open scoped Classical
namespace PairSearch

variable {s u : Finset ℕ} {c l : ℕ → ℝ} {x i j : ℕ} {p : Play}

/-- Before the first success, rows of strictly higher price precede
those with lower price. -/
def Respects (s : Finset ℕ) (l : ℕ → ℝ) (p : Play) :=
  ∀ i ∈ s, ∀ j ∈ s, l j < l i → p.first.lt i j

structure Good (s : Finset ℕ) (c l : ℕ → ℝ) : Prop where
  sorted : Desc s l
  balance : charge s c l = J c s
  upper : ∀ f, Weights s f → ∃ p, Respects s l p ∧
    bill s c f p ≤ mass s (fun i j => f i j * L l i j)

theorem pos_sum (h : Pos s c) (hs : s.Nonempty) : 0 < D c s := sum_pos h hs

theorem split_sum (hu : u ⊆ s) : D c (s \ u) = D c s - D c u := by
  unfold D
  exact eq_sub_of_add_eq (sum_sdiff hu)

theorem miss_sdiff (hu : u ⊆ s)
    (hp : Pos s c) (p : Play) :
    hit s c p i j ≤ hit u c p i j + (D c s - D c u) := by
  rw [hit,hit,← sum_sdiff hu,← split_sum hu,D]
  have e : (∑ h ∈ s \ u, if p.first.lt h i ∨ (p.last i).lt h j then c h else 0)
      ≤ ∑ h ∈ s \ u, c h := by
    refine sum_le_sum fun a ha => ?_
    have t := hp _ (mem_sdiff.mp ha).1
    split <;> linarith
  linarith only [e]

theorem restricted_cost (hu : u ⊆ s)
    (hp : Pos s c) (p : Play) :
    cost s c p i j ≤ cost u c p i j + (D c s - D c u) := by
  unfold cost
  split
  · exact miss_sdiff hu hp p
  exact miss_sdiff hu hp p

theorem early_cost (hu : u ⊆ s) (hi : i ∈ u) (hj : j ∈ u)
    (h : ∀ x ∈ s \ u, ∀ y ∈ u, p.first.lt x y) :
    cost s c p i j = cost u c p i j + (D c s - D c u) := by
  have g : ∀ a ∈ u, ∀ b : ℕ, hit s c p a b = hit u c p a b + (D c s - D c u) := by
    intro a ha b
    rw [hit,hit,← sum_sdiff hu,← split_sum hu,D]
    rw [sum_congr (s₁ := s \ u) (s₂ := s \ u) rfl (g := c)
      (fun k hk => by simp [h k hk a ha])]
    ring
  unfold cost
  split
  · exact g j hj i
  exact g i hi j

def inside (u : Finset ℕ) (f : ℕ → ℕ → ℝ) (i j : ℕ) :=
  if i ∈ u ∧ j ∈ u then f i j else 0

def outside (u : Finset ℕ) (f : ℕ → ℕ → ℝ) (i j : ℕ) :=
  if i ∈ u ∧ j ∈ u then 0 else f i j

theorem mass_inside (hu : u ⊆ s) (f : ℕ → ℕ → ℝ) :
    mass s (inside u f) = mass u f := by
  have g : ∀ i ∈ u, (∑ j ∈ s, inside u f i j) = ∑ j ∈ u, f i j := by
    intro i hi
    rw [← sum_sdiff hu]
    simp [inside,hi]
  unfold mass
  congr 2
  · rw [← sum_sdiff hu]
    rw [sum_eq_zero (fun i hi => by simp [inside,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl g
  rw [← sum_sdiff hu]
  rw [sum_eq_zero (fun i hi => by simp [inside,(mem_sdiff.mp hi).2]),zero_add]
  exact sum_congr rfl fun i hi => by simp [inside,hi]

theorem mass_inside_mul (hu : u ⊆ s) (f g : ℕ → ℕ → ℝ) :
    mass s (fun i j => inside u f i j * g i j) =
      mass u (fun i j => f i j * g i j) := by
  rw [← mass_inside hu (fun i j => f i j * g i j)]
  exact mass_eq fun i _ j _ => by unfold inside; split <;> simp

theorem mass_outside_mul (hu : u ⊆ s) (f g : ℕ → ℕ → ℝ) :
    mass s (fun i j => outside u f i j * g i j) =
      mass s (fun i j => f i j * g i j) - mass u (fun i j => f i j * g i j) := by
  rw [eq_sub_iff_add_eq,← mass_inside_mul hu f g,← mass_add]
  exact mass_eq fun i _ j _ => by unfold outside inside; split <;> simp

theorem mass_outside (hu : u ⊆ s) (f : ℕ → ℕ → ℝ) :
    mass s (outside u f) = mass s f - mass u f := by
  simpa using mass_outside_mul hu f (fun _ _ => 1)

end PairSearch
end
