import IntermediateRankDecay
import IntermediateWindowRatios

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles Real OpenMathResearch.LongCycleExcedances

/-- At every adjacent central balance, both directions of the original
coefficient ratio preserve geometric suppression by a factor below 1/150. -/
theorem original_intermediate_rank_suppression_from_two {n k h : ℕ} (hn : 1000 ≤ n) (hN : n ≤ 10000)
    (hc : 2*k ≤ n) (hK : n ≤ 21*k) (hh : 0 < h) (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊) :
    let α (r : ℕ) := (enumerator n k).coeff r/(r:ℝ)^n
    max (α h/α (h+1)) (α (h+1)/α h) * exp (-((n:ℝ)/((h:ℝ)+1)^2)) < 1/150 := by
  let v := sqrt (n:ℝ)
  let α := fun r : ℕ => (enumerator n k).coeff r/(r:ℝ)^n
  have hv2 : v^2=(n:ℝ) := sq_sqrt (by positivity)
  have hv : 31 ≤ v := le_of_sq_le_sq (by
    have hnr : (1000:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [hv2,hnr]) (sqrt_nonneg _)
  have hr : (h:ℝ) ≤ (7/20:ℝ)*v :=
    (Nat.cast_le.mpr hH).trans (Nat.floor_le (by positivity))
  have cap : (h:ℝ)+1 ≤ (153/400:ℝ)*v := by linarith only [hr,hv]
  have mesh : 4*(h+1)^2 ≤ n := by
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (h:ℝ)+1) cap 2
    rw [mul_pow,hv2] at sq
    have nn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    exact_mod_cast (show (4:ℝ)*((h:ℝ)+1)^2 ≤ n by nlinarith only [sq,nn])
  have mesh' : 4*h^2 ≤ n := (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_succ h) 2)).trans mesh
  have hpR : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have hpN : (0:ℝ) < (h:ℝ)+1 := by positivity
  have forward := original_intermediate_window_ratio_from_two hn hN hc hK hh (Nat.succ_pos h) mesh' (by omega)
  have back := original_intermediate_window_ratio_from_two hn hN hc hK (Nat.succ_pos h) hh mesh (by omega)
  change α h/α (h+1) ≤ (128/25:ℝ)*max 1 (((h+1:ℕ):ℝ)/h) at forward
  change α (h+1)/α h ≤ (128/25:ℝ)*max 1 ((h:ℝ)/(h+1:ℕ)) at back
  push_cast at forward back
  rw [max_eq_right ((one_le_div hpR).mpr (by linarith))] at forward
  rw [max_eq_left ((div_le_one hpN).mpr (by linarith)),mul_one] at back
  apply intermediate_rank_decay hn hh cap
  · intro _
    have hr2 : ((h:ℝ)+1)/(h:ℝ) ≤ 2 := (div_le_iff₀ hpR).mpr (by
      have hp : (1:ℝ) ≤ h := by exact_mod_cast hh
      linarith)
    exact max_le (by linarith only [forward,hr2]) (by linarith only [back])
  · intro hs
    have hr6 : ((h:ℝ)+1)/(h:ℝ) ≤ 7/6 := (div_le_iff₀ hpR).mpr (by
      have hp : (6:ℝ) ≤ h := by exact_mod_cast hs
      linarith)
    exact max_le (by linarith only [forward,hr6]) (by linarith only [back])

theorem original_intermediate_rank_suppression {n k h : ℕ} (hn : 1000 ≤ n) (hN : n ≤ 10000)
    (hc : 4*k ≤ n) (hK : n ≤ 21*k) (hh : 0 < h) (hH : h ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊) :
    let α (r : ℕ) := (enumerator n k).coeff r/(r:ℝ)^n
    max (α h/α (h+1)) (α (h+1)/α h) * exp (-((n:ℝ)/((h:ℝ)+1)^2)) < 1/150 :=
  original_intermediate_rank_suppression_from_two hn hN (by omega) hK hh hH

#print axioms original_intermediate_rank_suppression_from_two
#print axioms original_intermediate_rank_suppression
end RepositoryQuotientAudit
