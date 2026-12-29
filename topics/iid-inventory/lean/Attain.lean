import OrderClaim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Inventory
open Plan

theorem penalty_le {x y t : ℝ} (a : x ≤ y+t) (b : y ≤ x+t) :
    penalty x ≤ penalty y + 17*t := by
  unfold penalty
  rcases le_total 0 x with i | i <;> rcases le_total 0 y with j | j
  · rw [max_eq_left i,max_eq_left j,max_eq_right (neg_nonpos.mpr i),max_eq_right (neg_nonpos.mpr j)]
    linarith
  · rw [max_eq_left i,max_eq_right j,max_eq_right (neg_nonpos.mpr i),max_eq_left (neg_nonneg.mpr j)]
    linarith
  · rw [max_eq_right i,max_eq_left j,max_eq_left (neg_nonneg.mpr i),max_eq_right (neg_nonpos.mpr j)]
    linarith
  · rw [max_eq_right i,max_eq_right j,max_eq_left (neg_nonneg.mpr i),max_eq_left (neg_nonneg.mpr j)]
    linarith

/-- Reuse exactly the same tree after a stock perturbation. Each
history sees the same perturbation and unchanged procurement costs. -/
theorem lip {n : ℕ} (p : Plan n) {x y t : ℝ} (a : x ≤ y+t) (b : y ≤ x+t) :
    cost x p ≤ cost y p + (n:ℝ)*17*t := by
  induction p generalizing x y with
  | done => simp [cost]
  | order q p r u v =>
    have h : ∀ d : ℝ, x+q-d ≤ y+q-d+t := by intro d; linarith
    have k : ∀ d : ℝ, y+q-d ≤ x+q-d+t := by intro d; linarith
    rw [cost,cost, Nat.cast_succ]
    linarith only [penalty_le (h 2) (k 2),penalty_le (h 9) (k 9),
      u (h 2) (k 2),v (h 9) (k 9)]

/-- Elementary extreme-value argument. Without a minimum, a single
choice beats every point on a growing initial interval. A strict
improvement at the supremum extends that interval. -/
theorem least (f : ℝ → ℝ) (L : ℝ) (pos : 0 < L)
    (smooth : ∀ x y t : ℝ, x ≤ y+t → y ≤ x+t → f x ≤ f y + L*t) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 3 ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 3 → f q ≤ f r := by
  by_contra bad
  have improve (x : ℝ) (a : 0 ≤ x) (b : x ≤ 3) :
      ∃ y : ℝ, 0 ≤ y ∧ y ≤ 3 ∧ f y < f x := by
    by_contra no
    apply bad
    exact ⟨x,a,b,fun y c d => le_of_not_gt (fun e => no ⟨y,c,d,e⟩)⟩
  let S : Set ℝ := {x | x ≤ 3 ∧ ∃ q : ℝ, 0 ≤ q ∧ q ≤ 3 ∧
    ∀ r : ℝ, 0 ≤ r → r ≤ x → f q < f r}
  obtain ⟨a,a₀,a₁,ha⟩ := improve 0 le_rfl (by norm_num)
  have z : (0:ℝ) ∈ S := ⟨by norm_num,a,a₀,a₁,fun r u v => le_antisymm v u ▸ ha⟩
  have ne : S.Nonempty := ⟨0,z⟩
  have bd : BddAbove S := ⟨3,fun _ h => h.1⟩
  let m := sSup S
  have m₀ : 0 ≤ m := le_csSup bd z
  have m₁ : m ≤ 3 := csSup_le ne (fun _ h => h.1)
  obtain ⟨b,b₀,b₁,hb⟩ := improve m m₀ m₁
  let δ := (f m - f b)/(2*L)
  have δ₀ : 0 < δ := div_pos (sub_pos.mpr hb) (by linarith)
  have eq : δ*(2*L) = f m-f b := div_mul_cancel₀ _ (by linarith)
  obtain ⟨x,⟨_,c,c₀,c₁,hc⟩,hx⟩ := exists_lt_of_lt_csSup ne
    (show m-δ < sSup S from sub_lt_self _ δ₀)
  let d := min 3 (m+δ)
  have h (r : ℝ) (r₀ : 0 ≤ r) (rd : r ≤ d) : min (f b) (f c) < f r := by
    rcases le_total r x with small | big
    · exact lt_of_le_of_lt (min_le_right _ _) (hc r r₀ small)
    · have g := smooth m r δ (by linarith) (rd.trans (min_le_right _ _))
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith only [hb,g,eq])
  have d₁ : d ≤ 3 := min_le_left _ _
  have hd : d ∈ S := by
    refine ⟨d₁,?_⟩
    rcases le_total (f b) (f c) with i | i
    · rw [min_eq_left i] at h
      exact ⟨b,b₀,b₁,h⟩
    · rw [min_eq_right i] at h
      exact ⟨c,c₀,c₁,h⟩
  have md : d ≤ m := le_csSup bd hd
  have e : 3 ≤ d := le_of_not_gt (fun t =>
    (lt_irrefl d) (lt_min t (by linarith : d < m+δ)))
  obtain ⟨_,w,w₀,w₁,hw⟩ := hd
  exact lt_irrefl _ (hw w w₀ (w₁.trans e))

end Inventory
