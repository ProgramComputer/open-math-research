import MixedPrices

open Finset
noncomputable section
namespace Mixed
variable {n : ℕ} {f g : Fin n → ℝ → ℝ} {y : Fin n → ℝ}

def Balanced (k : ℕ) (f g : Fin n → ℝ → ℝ) (y : Fin n → ℝ) : Prop :=
  ∀ i j, 0 < y i → avg k f g i (y i) ≤ avg k f g j (y j)

def invSlope (g : Fin n → ℝ → ℝ) (y : Fin n → ℝ) (j : Fin n) : ℝ :=
  if 0 < y j then (g j (y j))⁻¹ else 0

def shift (k : ℕ) (T : ℝ) (g : Fin n → ℝ → ℝ) (y : Fin n → ℝ) (d : ℝ) :=
  (d - T/k) / (∑ j, invSlope g y j)

/-- A demand lies in the interval if its proposed shares on every used link
are nonnegative and its marginal never exceeds a dormant link's entry price. -/
def Band (k : ℕ) (T : ℝ) (f g : Fin n → ℝ → ℝ) (y : Fin n → ℝ) (d : ℝ) : Prop :=
  (∀ j, 0 ≤ y j / k + shift k T g y d * invSlope g y j) ∧
    ∀ i j, 0 < y i → y j = 0 → avg k f g i (y i) + shift k T g y d ≤ f j 0

lemma Regular.slope_pos (hf : Regular f g) (i : Fin n) {x : ℝ} (hx : 0 < x) :
    0 < g i x := by
  have h := hf.support i hx.le le_rfl
  have hi := hf.inc i (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  by_contra! hn
  nlinarith only [h, hi, mul_nonpos_of_nonpos_of_nonneg hn hx.le]

lemma inv_sum_pos (hf : Regular f g) (hy : ∀ j, 0 ≤ y j) (ht : 0 < ∑ j, y j) :
    0 < ∑ j, invSlope g y j := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < y i := by
    by_contra! hh
    exact ht.not_ge (sum_nonpos fun j _ => hh j)
  apply sum_pos'
  · intro j _
    unfold invSlope
    split
    · exact inv_nonneg.mpr (hf.slope j (hy j))
    · exact le_rfl
  · refine ⟨i, mem_univ i, ?_⟩
    rw [invSlope, ite_eq_left hi]
    exact inv_pos.mpr (hf.slope_pos i hi)

end Mixed
