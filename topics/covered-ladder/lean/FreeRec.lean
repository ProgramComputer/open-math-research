import FreeGraph
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Positivity

namespace Free

open Polynomial
open scoped Classical

noncomputable section

theorem poly_one : poly 1 = 1 + X := by
  rw [poly_row]
  rfl

theorem poly_two : poly 2 = 1 + 13*X + 2*X^2 := by
  rw [poly_row]
  simp [row, advance]
  ring

theorem poly_three : poly 3 = 1 + 80*X + 44*X^2 + 3*X^3 := by
  rw [poly_row]
  simp [row, advance]
  ring

theorem recPoly (n : ℕ) :
    poly (n+4) = (7+2*X)*poly (n+3) + (-11+3*X)*poly (n+2) +
      ((1-X)*(X^2+7))*poly (n+1) + (-2*(1-X)^3)*poly n := by
  cases n with
  | zero =>
    rw [poly_zero, poly_one, poly_two, poly_three, poly_row 3]
    simp [row, advance]
    ring
  | succ n =>
    change poly (n+4+1) = (7+2*X)*poly (n+3+1) + (-11+3*X)*poly (n+2+1) +
      ((1-X)*(X^2+7))*poly (n+1+1) + (-2*(1-X)^3)*poly (n+1)
    simp only [poly_row, row]
    generalize row n = v
    simp only [advance]
    ring

def F (x : ℝ) (n : ℕ) : ℝ := (poly n).eval (-x)

theorem F0 (x : ℝ) : F x 0 = 1 := by simp [F, poly_zero]

theorem F1 (x : ℝ) : F x 1 = 1-x := by simp [F, poly_one, sub_eq_add_neg]

theorem F2 (x : ℝ) : F x 2 = 1-13*x+2*x^2 := by
  simp [F, poly_two]
  ring

theorem F3 (x : ℝ) : F x 3 = 1-80*x+44*x^2-3*x^3 := by
  simp [F, poly_three]
  ring

theorem recF (x : ℝ) (n : ℕ) :
    F x (n+4) = (7-2*x)*F x (n+3) + (-11-3*x)*F x (n+2) +
      ((1+x)*(x^2+7))*F x (n+1) + (-2*(1+x)^3)*F x n := by
  unfold F
  rw [recPoly]
  simp
  ring

theorem degree_le (n : ℕ) : (poly n).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [poly_zero]; compute_degree
    | 1 => rw [poly_one]; compute_degree
    | 2 => rw [poly_two]; compute_degree
    | 3 => rw [poly_three]; compute_degree
    | n+4 =>
      have h3 := ih (n+3) (by omega)
      have h2 := ih (n+2) (by omega)
      have h1 := ih (n+1) (by omega)
      have h0 := ih n (by omega)
      have c3 : (7+2*X : ℝ[X]).natDegree ≤ 1 := by compute_degree
      have c2 : (-11+3*X : ℝ[X]).natDegree ≤ 1 := by compute_degree
      have c1 : ((1-X)*(X^2+7) : ℝ[X]).natDegree ≤ 3 := by compute_degree
      have c0 : (-2*(1-X)^3 : ℝ[X]).natDegree ≤ 3 := by compute_degree
      rw [recPoly]
      apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · apply natDegree_add_le_of_degree_le
          · exact (natDegree_mul_le_of_le c3 h3).trans (by omega)
          · exact (natDegree_mul_le_of_le c2 h2).trans (by omega)
        · exact (natDegree_mul_le_of_le c1 h1).trans (by omega)
      · exact (natDegree_mul_le_of_le c0 h0).trans (by omega)


private def rungPacking (n : ℕ) : Six.Packing :=
  (Finset.range n).image fun i => {Six.rung i}

private theorem rung_mem_grid {i n : ℕ} (h : i < n) : Six.rung i ∈ Six.grid n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hi : i = 0 := by omega
      subst i
      simp [Six.grid]
    | succ n =>
      rw [Six.grid]
      by_cases hi : i = n+1
      · simp [hi]
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (ih (by omega))))

private theorem card_rungPacking (n : ℕ) : (rungPacking n).card = n := by
  unfold rungPacking
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    have he := Finset.singleton_inj.mp h
    exact congrArg (fun e : Six.Edge => e.1.1) he

private theorem rungPacking_mem (n : ℕ) : rungPacking n ∈ boards n := by
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powerset.mpr
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    simpa only [Finset.mem_powerset, Finset.singleton_subset_iff] using
      rung_mem_grid (Finset.mem_range.mp hi)
  · constructor
    · intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact Six.Connected.one (Six.rung i)
    · intro a ha b hb hm
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨v, ⟨e, he, hut⟩, ⟨f, hf, hvt⟩⟩ := hm
      have h₁ : e = Six.rung i := Finset.mem_singleton.mp he
      have h₂ : f = Six.rung j := Finset.mem_singleton.mp hf
      subst e f
      have hv₁ : i = v.1 := by
        rcases hut with h | h <;> exact congrArg Prod.fst h
      have hv₂ : j = v.1 := by
        rcases hvt with h | h <;> exact congrArg Prod.fst h
      rw [hv₁, hv₂]

private theorem coeff_pos_of_board {n : ℕ} {p : Six.Packing} (h : p ∈ boards n) :
    0 < (poly n).coeff p.card := by
  unfold poly
  rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_X_pow]
  apply Finset.sum_pos_iff_of_nonneg (fun q _ => ?_) |>.2
  · exact ⟨p, h, by simp⟩
  · split <;> norm_num

theorem degree (n : ℕ) : (poly n).natDegree = n := by
  apply le_antisymm (degree_le n)
  apply le_natDegree_of_ne_zero
  simpa [card_rungPacking] using (coeff_pos_of_board (rungPacking_mem n)).ne'

theorem lead (n : ℕ) : 0 < (poly n).leadingCoeff := by
  unfold leadingCoeff
  rw [degree]
  simpa [card_rungPacking] using coeff_pos_of_board (rungPacking_mem n)

theorem zero (n : ℕ) : 0 < (poly n).eval 0 := by
  have hp : ∅ ∈ boards n := by simp [boards, Six.Valid]
  simpa [coeff_zero_eq_eval_zero] using coeff_pos_of_board hp

end
end Free
