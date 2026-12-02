import IntermediatePoissonTail

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real

/-- The positive terms in the absolute frequency bound for the original
cutoff-log coefficient, with the first omitted mode charged geometrically. -/
theorem normalized_moment_frequency_box {s u r R : ℝ} (hu : 0 < u) (hs : u ≤ s)
    (hr : 0 ≤ r) (hR : r ≤ R) {j F : ℕ} {g : ℂ}
    (moment : HasSum (fun i : ℕ => ((-exp (-s):ℝ):ℂ)^(i+1) * ((i+1:ℕ):ℂ)^(j-1))
      (-g*(j.factorial:ℂ)))
    (hcut : ((j-1:ℕ):ℝ) ≤ ((F+1:ℕ):ℝ)*(u/2)) :
    ‖(r:ℂ)^j*g‖ ≤
      (∑ i ∈ range F, poissonCoefficientTerm u R j (i+1)) +
        poissonCoefficientTerm u R j (F+1)/(1-exp (-u/2)) := by
  let t (i : ℕ) := poissonCoefficientTerm u R j (i+1)
  have ht := poissonCoefficientTerm_tail hu (hr.trans hR) (Nat.succ_pos F) hcut
  have eqtail : (fun i : ℕ => t (i+F)) = (fun i => poissonCoefficientTerm u R j ((F+1)+i)) := by
    funext i; dsimp only [t]; rw [show i+F+1=F+1+i by omega]
  have htail : Summable (fun i => t (i+F)) := by rw [eqtail]; exact ht.1
  have htS : Summable t := (summable_nat_add_iff F).mp htail
  have total : (∑' i, t i) ≤ (∑ i ∈ range F, t i) +
      poissonCoefficientTerm u R j (F+1)/(1-exp (-u/2)) := by
    rw [←htS.sum_add_tsum_nat_add F]
    apply add_le_add_right
    change (∑' i, (fun m => t (m+F)) i) ≤ _
    rw [eqtail]
    exact ht.2
  let f (i : ℕ) := ((-exp (-s):ℝ):ℂ)^(i+1) * ((i+1:ℕ):ℂ)^(j-1)
  let v := -((r:ℂ)^j)/(j.factorial:ℂ)
  have h := moment.mul_right v
  have hn (i : ℕ) : ‖f i * v‖ ≤ t i := by
    let a : ℕ := i+1
    have he : (exp (-s))^a ≤ exp (-(a:ℝ)*u) := by
      rw [←Real.exp_nat_mul]
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg a)]
    have hp := pow_le_pow_left₀ hr hR j
    have hA : 0 ≤ (a:ℝ)^(j-1) := by positivity
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right he hA) hp (pow_nonneg hr j)
      (mul_nonneg (exp_pos _).le hA)
    have hfac : 0 ≤ (j.factorial:ℝ) := by positivity
    apply le_trans _ (div_le_div_of_nonneg_right hh hfac)
    dsimp only [f,v]
    simp only [norm_mul,norm_pow,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (exp_pos _),abs_of_nonneg hr,Complex.norm_natCast]
    dsimp only [a]
    apply le_of_eq
    ring
  have normS := Summable.of_nonneg_of_le (fun i => norm_nonneg (f i*v)) hn htS
  have named : HasSum (fun i => f i*v) ((r:ℂ)^j*g) := by
    have heq : -g*(j.factorial:ℂ)*v = (r:ℂ)^j*g := by
      dsimp only [v]
      have hf : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      calc
        _ = ((-g)*(-((r:ℂ)^j))) * ((j.factorial:ℂ)/(j.factorial:ℂ)) := by ring
        _ = _ := by rw [div_self hf]; ring
    rw [←heq]
    exact h
  rw [←named.tsum_eq]
  exact (norm_tsum_le_tsum_norm normS).trans ((normS.tsum_le_tsum hn htS).trans total)

#print axioms normalized_moment_frequency_box
end OpenMathResearch.LongCycleExcedances
