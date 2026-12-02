import OriginalIntermediateUpper
import IntermediateColorLower
import IntermediateRatioConstant

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles Real OpenMathResearch.LongCycleExcedances

/-- Compare distinct positive ranks of a single actual row. The numerator
rank may run to the end of the near mesh; the denominator rank is central. -/
theorem original_intermediate_window_ratio_from_two {n k p q : ℕ} (hn : 1000 ≤ n) (hN : n ≤ 10000)
    (hc : 2*k ≤ n) (hK : n ≤ 21*k) (hp : 0 < p) (hq : 0 < q) (hmesh : 4*p^2 ≤ n)
    (hcentral : q ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊+1) :
    let α (r : ℕ) := (enumerator n k).coeff r/(r:ℝ)^n
    α p/α q ≤ (128/25:ℝ)*max 1 ((q:ℝ)/p) := by
  let α := fun r : ℕ => (enumerator n k).coeff r/(r:ℝ)^n
  let x := (k:ℝ)*p/n
  let y := (k:ℝ)*q/n
  let t := max 1 ((q:ℝ)/p)
  have hk : 2 ≤ k := by omega
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpR : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have hkR : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hx : 0 < x := by dsimp only [x]; positivity
  have hD : 0 < 1+(8/3:ℝ)*y := by dsimp only [y]; positivity
  have hα := original_intermediate_front_alpha_lower_at_rank_from_two hn hN hq hc hK hcentral
  change 99/(100*(1+(8/3:ℝ)*y)) ≤ α q at hα
  have hb : 0 < α q := (div_pos (by norm_num) (by positivity)).trans_le hα
  have hBy := (div_le_iff₀ (show 0 < 100*(1+(8/3:ℝ)*y) by positivity)).mp hα
  have htop := intermediate_original_coefficient_upper (by omega) hk (by omega) hp hmesh
  change α p ≤ 1 ∧ α p ≤ (151/100)/x at htop
  have ht : (q:ℝ)/p ≤ t := le_max_right _ _
  have hxy : y = x*((q:ℝ)/p) := by dsimp only [x,y]; field_simp
  apply intermediate_coefficient_ratio_bound (A:=α p) (B:=α q) (x:=x) (y:=y) (t:=t)
    (div_nonneg (RunColors.original_coeff_envelope n k p hk).1 (by positivity)) hb
    (le_max_left _ _) htop.1 ((le_div_iff₀ hx).mp htop.2)
  · rw [hxy]; exact mul_le_mul_of_nonneg_left ht hx.le
  · linarith only [hBy]

theorem original_intermediate_window_ratio {n k p q : ℕ} (hn : 1000 ≤ n) (hN : n ≤ 10000)
    (hc : 4*k ≤ n) (hK : n ≤ 21*k) (hp : 0 < p) (hq : 0 < q) (hmesh : 4*p^2 ≤ n)
    (hcentral : q ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊+1) :
    let α (r : ℕ) := (enumerator n k).coeff r/(r:ℝ)^n
    α p/α q ≤ (128/25:ℝ)*max 1 ((q:ℝ)/p) :=
  original_intermediate_window_ratio_from_two hn hN (by omega) hK hp hq hmesh hcentral

#print axioms original_intermediate_window_ratio_from_two
#print axioms original_intermediate_window_ratio
end RepositoryQuotientAudit
