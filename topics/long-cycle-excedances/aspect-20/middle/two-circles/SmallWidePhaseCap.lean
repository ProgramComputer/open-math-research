import SmallWideJoinAngle
import SmallRowScaleOrder
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real LongCycles OpenMathResearch.LongCycleExcedances
open private small_row_scale_mesh from SmallRowScaleOrder

/-- The entire last exterior window precedes the four-fifths phase
sample, including at every increase of the integer exterior rank. -/
theorem original_small_window_before_four_fifths {n k : ℕ} (hn : 251 ≤ n)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    (23/20:ℝ)*intermediateExteriorScale n k (uniformJoinRank n) <
      exp (-smallWideJoinLog n) := by
  let H := uniformJoinRank n
  let h : ℝ := H
  let z := sqrt (n:ℝ)
  obtain ⟨hRank,hHalf,_,hFourFifths⟩ := small_wide_join_rank_bounds hn
  have hRankR : (5:ℝ) ≤ h := by dsimp only [h,H]; exact_mod_cast hRank
  have hpos : 0 < h := by linarith only [hRankR]
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hz₂ : z^2 = n := sq_sqrt hn₀.le
  have hProd : (h+1/2)*(h+4/5) ≤ (191/500:ℝ)*(401/1000)*n := by
    calc
      _ ≤ ((191/500:ℝ)*z)*((401/1000:ℝ)*z) :=
        mul_le_mul hHalf hFourFifths (by positivity) (by positivity)
      _ = _ := by rw [←hz₂]; ring
  have hGap :
      (n:ℝ)/(h+1/2)-n/(h+4/5) = ((3/10:ℝ)*n)/((h+1/2)*(h+4/5)) := by
    field_simp
    ring
  have hPay : (39/20:ℝ) < (n:ℝ)/(h+1/2)-n/(h+4/5) := by
    rw [hGap]
    apply (lt_div_iff₀ (by positivity : 0 < (h+1/2)*(h+4/5))).mpr
    nlinarith only [hProd,hn₀]
  have hmid := mul_le_mul_of_nonneg_left (front_log_midpoint hpos) hn₀.le
  rw [mul_one_div] at hmid
  let α := windowAlpha (enumerator n k) n
  have hRatio := original_weighted_coefficient_ratio (p:=H) (q:=H+1)
    (by omega : 64 ≤ n) hk hkn (Nat.cast_pos.mp hpos) (by omega)
    (small_row_scale_mesh hn (by rfl))
  change α H/α (H+1) ≤ 5*max 1 (((H+1:ℕ):ℝ)/h) at hRatio
  have hmax : max 1 (((H+1:ℕ):ℝ)/h) ≤ (6/5:ℝ) := by
    apply max_le (by norm_num)
    push_cast
    apply (div_le_iff₀ hpos).mpr
    change h+1 ≤ 6/5*h
    linarith only [hRankR]
  have hScale : (23/20:ℝ)*(α H/α (H+1)) ≤ 7 := by linarith only [hRatio,hmax]
  have hScalePow := mul_le_mul_of_nonneg_right hScale (show 0 ≤ (h/(h+1))^n by positivity)
  apply (show (23/20:ℝ)*intermediateExteriorScale n k H ≤ 7*(h/(h+1))^n by
    simpa only [intermediateExteriorScale,←mul_assoc] using hScalePow).trans_lt
  have hlog7 : log (7:ℝ) < 39/20 := by
    apply (log_lt_iff_lt_exp (by norm_num)).mpr
    have ht := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 39/20) 7
    norm_num [Finset.sum_range_succ,Nat.factorial] at ht
    linarith only [ht]
  have hlogdiv : log (h/(h+1)) = -log (1+1/h) := by
    rw [←log_inv]
    congr 1
    field_simp
  have hseam : smallWideJoinLog n < (n:ℝ)/(h+4/5) :=
    (small_wide_join_geometry hn).2.2.2.1
  apply (log_lt_iff_lt_exp (by positivity)).mpr
  rw [log_mul (by norm_num) (by positivity),log_pow,hlogdiv]
  linarith only [hlog7,hseam,hmid,hPay]

#print axioms original_small_window_before_four_fifths
end RepositoryQuotientAudit
