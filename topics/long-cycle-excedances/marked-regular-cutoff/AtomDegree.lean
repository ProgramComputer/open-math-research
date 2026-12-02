import MarkedRegular

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset PowerSeries
open scoped PowerSeries

/-- Keep the constant choice and only the primitive's first admissible degree. -/
def cutoffAtomFactor (k : ℕ) (F : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  1 + PowerSeries.monomial k (PowerSeries.coeff k F)

private theorem atom_step (F : ℂ⟦X⟧) (k n : ℕ) (c : ℂ) :
    coeff n ((1+monomial k c)*F) =
      coeff n F + (if k ≤ n then c*coeff (n-k) F else 0) := by
  have hm : monomial k c = C c*X^k := by
    ext j
    rw [coeff_monomial,coeff_C_mul_X_pow]
  rw [add_mul,one_mul,map_add,hm,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  split_ifs <;> simp

/-- Choosing only cutoff-degree factors cannot give a nonmultiple. -/
theorem cutoff_atoms_supported {ι : Type*} (S : Finset ι) (k : ℕ) (c : ι → ℂ) :
    ∀ n, ¬k ∣ n → coeff n (∏ q ∈ S, (1+monomial k (c q)))=0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro n hn
    simp [coeff_one,show n ≠ 0 by rintro rfl; exact hn (dvd_zero _)]
  | @insert q T hq ih =>
    intro n hn
    rw [prod_insert hq,atom_step,ih n hn,zero_add]
    split
    · rename_i h
      have hnot : ¬k ∣ n-k := by
        intro hd
        exact hn (by simpa only [Nat.sub_add_cancel h] using dvd_add hd (dvd_refl k))
      rw [ih _ hnot,mul_zero]
    · rfl

/-- At a multiple of k, the coefficient of the product of cutoff atoms has
the factorial gain from choosing distinct pole factors. -/
theorem cutoff_atoms_factorial {ι : Type*} (S : Finset ι) {k : ℕ} (hk : 0<k) (c : ι → ℂ) :
    ∀ h : ℕ, ‖coeff (h*k) (∏ q ∈ S, (1+monomial k (c q)))‖ ≤
      (∑ q ∈ S, ‖c q‖)^h/(h.factorial:ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro h
    cases h with
    | zero => simp
    | succ j =>
      simp [coeff_one,show (j+1)*k ≠ 0 by positivity]
  | @insert q T hq ih =>
    intro h
    rw [prod_insert hq,sum_insert hq,atom_step]
    let J := ∑ i ∈ T, ‖c i‖
    have hp : 0 ≤ J := sum_nonneg (fun _ _ => norm_nonneg _)
    cases h with
    | zero => simpa [hk.not_ge] using ih 0
    | succ h =>
      have hmul : k ≤ (h+1)*k := by rw [Nat.succ_mul]; omega
      rw [if_pos hmul,show (h+1)*k-k=h*k by rw [Nat.succ_mul]; omega]
      apply (norm_add_le ..).trans
      rw [norm_mul]
      apply (add_le_add (ih (h+1)) (mul_le_mul_of_nonneg_left (ih h) (norm_nonneg _))).trans
      change J^(h+1)/((h+1).factorial:ℝ) + ‖c q‖*(J^h/(h.factorial:ℝ)) ≤
        (‖c q‖+J)^(h+1)/((h+1).factorial:ℝ)
      have ht := pow_add_mul_le_add_pow (b:=‖c q‖) hp (by positivity) (h+1)
      rw [Nat.add_sub_cancel,add_comm J] at ht
      have hf : (0:ℝ) < h.factorial := by exact_mod_cast Nat.factorial_pos h
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      apply (le_div_iff₀ (mul_pos (by positivity) hf)).mpr
      calc
        _ = J^(h+1) + ((h+1:ℕ):ℝ)*J^h*‖c q‖ := by
          push_cast
          field_simp
        _ ≤ _ := ht

#print axioms cutoff_atoms_supported
#print axioms cutoff_atoms_factorial
end OpenMathResearch.LongCycleExcedances
