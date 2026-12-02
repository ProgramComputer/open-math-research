import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real

/-- The positive Fourier-frequency contribution at an upper principal radius. -/
def poissonCoefficientTerm (s R : ℝ) (j m : ℕ) : ℝ :=
  exp (-(m:ℝ)*s) * (m:ℝ)^(j-1) * R^j / (j.factorial:ℝ)

theorem poissonCoefficientTerm_step {s R : ℝ} (hR : 0 ≤ R) {j m : ℕ} (hm : 0 < m)
    (hcut : ((j-1:ℕ):ℝ) ≤ (m:ℝ)*(s/2)) :
    poissonCoefficientTerm s R j (m+1) ≤ exp (-s/2)*poissonCoefficientTerm s R j m := by
  let d := j-1
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hsmall : (d:ℝ)*(1/m) ≤ s/2 := by
    rw [←div_eq_mul_one_div]
    exact (div_le_iff₀ hm').mpr (by simpa only [mul_comm] using hcut)
  have h1 : 1+1/(m:ℝ) ≤ exp (1/(m:ℝ)) := by linarith only [add_one_le_exp (1/(m:ℝ))]
  have hx : (1+1/(m:ℝ))^d ≤ exp (s/2) := by
    apply (pow_le_pow_left₀ (by positivity) h1 d).trans
    rw [←Real.exp_nat_mul]
    exact exp_le_exp.mpr hsmall
  have he : (m:ℝ)+1 = m*(1+1/(m:ℝ)) := by field_simp
  have hpow : ((m:ℝ)+1)^d ≤ (m:ℝ)^d * exp (s/2) := by
    rw [he,mul_pow]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hfac : 0 ≤ exp (-((m:ℝ)+1)*s)*R^j/(j.factorial:ℝ) := by positivity
  have heq : exp (-((m:ℝ)+1)*s)*exp (s/2) = exp (-s/2)*exp (-(m:ℝ)*s) := by
    rw [←exp_add,←exp_add]
    congr 1
    ring
  unfold poissonCoefficientTerm
  push_cast
  change exp (-((m:ℝ)+1)*s)*((m:ℝ)+1)^d*R^j/(j.factorial:ℝ) ≤ _
  calc
    _ = (exp (-((m:ℝ)+1)*s)*R^j/(j.factorial:ℝ))*((m:ℝ)+1)^d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow hfac
    _ = (exp (-((m:ℝ)+1)*s)*exp (s/2))*((m:ℝ)^d*R^j/(j.factorial:ℝ)) := by ring
    _ = _ := by rw [heq]; dsimp only [d]; ring

/-- The first omitted mode bounds the entire positive-frequency tail. -/
theorem poissonCoefficientTerm_tail {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R)
    {j F : ℕ} (hF : 0 < F) (hcut : ((j-1:ℕ):ℝ) ≤ (F:ℝ)*(s/2)) :
    Summable (fun i : ℕ => poissonCoefficientTerm s R j (F+i)) ∧
    ∑' i : ℕ, poissonCoefficientTerm s R j (F+i) ≤
      poissonCoefficientTerm s R j F / (1-exp (-s/2)) := by
  let q := exp (-s/2)
  let v := poissonCoefficientTerm s R j F
  have hq : 0 ≤ q := (exp_pos _).le
  have hlt : q < 1 := exp_lt_one_iff.mpr (by linarith)
  have nonnegative (i : ℕ) : 0 ≤ poissonCoefficientTerm s R j i := by
    unfold poissonCoefficientTerm; positivity
  have hbounds (i : ℕ) : poissonCoefficientTerm s R j (F+i) ≤ q^i*v := by
    induction i with
    | zero => simp [v]
    | succ i ih =>
      have h : (F:ℝ) ≤ (F+i:ℕ) := by exact_mod_cast (Nat.le_add_right F i)
      have hstep := poissonCoefficientTerm_step hR (show 0<F+i by omega)
        (hcut.trans (mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ s/2)))
      exact hstep.trans ((mul_le_mul_of_nonneg_left ih hq).trans_eq (by rw [pow_succ]; ring))
  have geom := (hasSum_geometric_of_lt_one hq hlt).mul_right v
  have finite := Summable.of_nonneg_of_le (fun i => nonnegative (F+i)) hbounds geom.summable
  refine ⟨finite,?_⟩
  exact (finite.tsum_le_tsum hbounds geom.summable).trans_eq (geom.tsum_eq.trans (by
    change (1-q)⁻¹*v = v/(1-q)
    rw [div_eq_mul_inv,mul_comm]))

#print axioms poissonCoefficientTerm_step
#print axioms poissonCoefficientTerm_tail
end OpenMathResearch.LongCycleExcedances
