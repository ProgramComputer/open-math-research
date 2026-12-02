import PointedCycleExp
import CutoffFormalExp

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset PowerSeries
open scoped PowerSeries

theorem coeff_product_before_start {P Q : ℂ⟦X⟧} {a b n : ℕ}
    (hP : VanishesBelow a P) (hQ : VanishesBelow b Q) (hn : n < a+b) :
    coeff n (P*Q) = 0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  intro u hu
  have he := mem_antidiagonal.mp hu
  by_cases h : u.1 < a
  · rw [hP _ h,zero_mul]
  · rw [hQ _ (by omega),mul_zero]

theorem coeff_product_at_start {P Q : ℂ⟦X⟧} {a b : ℕ}
    (hP : VanishesBelow a P) (hQ : VanishesBelow b Q) :
    coeff (a+b) (P*Q) = coeff a P*coeff b Q := by
  rw [coeff_mul]
  apply sum_eq_single (a,b)
  · intro u hu hne
    have he := mem_antidiagonal.mp hu
    by_cases h : u.1 < a
    · rw [hP _ h,zero_mul]
    · have h' : u.2 < b := by
        by_contra! hn
        exact hne (Prod.ext (by omega) (by omega))
      rw [hQ _ h',mul_zero]
  · exact fun h => (h (mem_antidiagonal.mpr rfl)).elim

theorem coeff_power_at_first_cycle {F : ℂ⟦X⟧} {k : ℕ}
    (hF : VanishesBelow k F) (j : ℕ) :
    coeff (j*k) (F^j) = (coeff k F)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,pow_succ,coeff_product_at_start (fun m hm => coeff_pow_of_lt_cutoff hF hm) hF,ih,pow_succ]

/-- Below the fifth-cycle transition the cubic remainder has only its
first coefficient. This handles the first four-cycle successor exactly. -/
theorem first_fourth_cycle {Q F : ℂ⟦X⟧} {n k : ℕ}
    (hQ : VanishesBelow k Q) (hF : VanishesBelow k F) (hn : n ≤ 4*k) :
    coeff n (Q*F^3) = if n=4*k then coeff k Q * (coeff k F)^3 else 0 := by
  by_cases he : n=4*k
  · rw [if_pos he,he,show 4*k=k+3*k by omega,
      coeff_product_at_start hQ (fun m hm => coeff_pow_of_lt_cutoff hF hm),
      coeff_power_at_first_cycle hF]
  · rw [if_neg he]
    exact coeff_product_before_start hQ (fun m hm => coeff_pow_of_lt_cutoff hF hm) (by omega)

/-- Adding absent cycle counts changes no coefficient below the given row. -/
theorem pointed_four_terms {Q F : ℂ⟦X⟧} {n k : ℕ} (hk : 0 < k)
    (hQ : VanishesBelow k Q) (hF : VanishesBelow k F) (hn : n < 5*k) :
    (∑ j ∈ range (n/k), coeff n (Q*F^j)/(j.factorial:ℂ)) =
      coeff n Q + coeff n (Q*F) + coeff n (Q*F^2)/2 + coeff n (Q*F^3)/6 := by
  have hcap : n/k ≤ 4 := by
    have h := (Nat.div_lt_iff_lt_mul hk).mpr hn
    omega
  calc
    _ = ∑ j ∈ range 4, coeff n (Q*F^j)/(j.factorial:ℂ) := by
      apply sum_subset (range_mono hcap)
      intro j _ hx
      have hj : n/k < j+1 := by simp only [mem_range] at hx; omega
      have hnj : n < k+j*k := by
        simpa only [Nat.succ_mul,Nat.add_comm] using (Nat.div_lt_iff_lt_mul hk).mp hj
      rw [coeff_product_before_start hQ (fun m hm => coeff_pow_of_lt_cutoff hF hm) hnj,zero_div]
    _ = _ := by norm_num [sum_range_succ,Nat.factorial]

#print axioms first_fourth_cycle
#print axioms pointed_four_terms
end OpenMathResearch.LongCycleExcedances
