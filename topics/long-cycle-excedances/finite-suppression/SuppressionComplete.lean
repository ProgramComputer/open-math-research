import SuppressionBoxTransfer
import FactorFiveSuppression

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles Real OpenMathResearch.FiniteSuppression

/-- Uniform angular suppression for adjacent ranks in the intermediate-size original row. -/
theorem original_small_intermediate_suppression {n k h : ℕ} (hn : 251 ≤ n)
    (hN : n < 1000) (hk : 8 ≤ k) (hkn : 2*k ≤ n) (hh : 0<h)
    (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊) :
    let α (p : ℕ) := (enumerator n k).coeff p/(p:ℝ)^n
    max (α h/α (h+1)) (α (h+1)/α h)*exp (-((n:ℝ)/((h:ℝ)+1)^2)) < 1/150 := by
  have hr : (h:ℝ) ≤ (7/20:ℝ)*sqrt (n:ℝ) :=
    (Nat.cast_le.mpr hH).trans (Nat.floor_le (by positivity))
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg h : (0:ℝ)≤h) hr 2
  have ns := sq_sqrt (Nat.cast_nonneg n : (0:ℝ)≤n)
  have geom : 400*h^2 ≤ 49*n := by
    exact_mod_cast (show (400:ℝ)*(h:ℝ)^2 ≤ 49*(n:ℝ) by nlinarith only [sq,ns])
  have cap : h≤11 := by
    by_contra! he
    have hz := Nat.pow_le_pow_left (show 12≤h by omega) 2
    norm_num at hz
    omega
  rcases suppression_box_cover hh cap hn hk hkn geom with hx|⟨b,hb,hcov⟩
  · exact small_row_suppression_of_exp hn (by omega) (by omega) hh hH
      (fallback_threshold_real hh cap hx)
  · exact original_box_suppression hb hcov

#print axioms original_small_intermediate_suppression
end RepositoryQuotientAudit
