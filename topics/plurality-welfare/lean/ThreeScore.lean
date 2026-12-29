import Three

noncomputable section
namespace Vote
open Finset

def curve (a b : ℕ) (p : ℝ) :=
  p*(3*a*(1-p)^2 + 3*b*p*(1-p) + 9*p^2)

theorem response (P : Nine) (x : Fin 3) (p : ℝ) :
    above P x p = curve (top P x) (pair P x) p := by
  have e (i : Fin 9) : reach p 3 (P.rank i x) =
      (if P.rank i x = 1 then 1 else 0 : ℝ)*(3*p*(1-p)^2) +
      (if P.rank i x ≤ 2 then 1 else 0 : ℝ)*(3*p^2*(1-p)) + p^3 := by
    have g : P.rank i x = 1 ∨ P.rank i x = 2 ∨ P.rank i x = 3 := by
      have := P.valid i x; omega
    rcases g with h|h|h <;> rw [h] <;> norm_num [reach] <;> ring
  unfold above curve
  simp_rw [e]
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,sum_boole,sum_boole]
  unfold top pair
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem curve_bound {a b c d : ℕ} (e : good a b c d) (p : ℝ)
    (h : 0 ≤ p) (g : p ≤ 1) :
    (3/4)*curve c d p ≤ curve a b p := by
  unfold curve
  rw [← mul_assoc, mul_comm (3/4:ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h
  have k : 0 ≤ p*(1-p) := mul_nonneg h (sub_nonneg.mpr g)
  rcases e with ⟨e,f⟩ | ⟨e,f⟩
  · have i : 3*(c:ℝ) ≤ 4*a := by exact_mod_cast e
    have j : 3*(d:ℝ) ≤ 4*b := by exact_mod_cast f
    linarith only [mul_le_mul_of_nonneg_right i (sq_nonneg (1-p)),
      mul_le_mul_of_nonneg_right j k,sq_nonneg p]
  · have i : 3*(c:ℝ)+5 ≤ 4*a := by exact_mod_cast e
    have j : 3*(d:ℝ) ≤ 4*b+7 := by exact_mod_cast f
    linarith only [mul_le_mul_of_nonneg_right i (sq_nonneg (1-p)),
      mul_le_mul_of_nonneg_right j k,sq_nonneg (10*(1-p)-7*p),sq_nonneg p]

theorem three_rule (P : Nine) : ∃ x, safe P x (3/4) := by
  obtain ⟨x,hx⟩ := choose P
  refine ⟨x,safe_of_levels P x (by norm_num) ?_⟩
  intro y p h g
  rw [response, response]
  exact curve_bound (hx y) p h g

end Vote
end
