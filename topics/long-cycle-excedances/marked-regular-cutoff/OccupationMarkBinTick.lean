import OccupationHeadBin

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability OccupationCertificate

theorem occupation_mark_bin_tick (s : Slab)
    (a : ℤ) (b : ℕ) (Q : Array ℕ) :
    let p := (occupationPole a).natAbs
    let r := occupationLength ((s.lower:ℝ)-1) b
    let W := (radialKernel s (p:ℤ) 1:ℝ)
    2*W*(if b ≤ s.lastMarked then occupationRegWeight r*occupationStar s.exponent s.minCutoff
      s.load s.upper (r-1/(s.minCutoff:ℝ)) a/(s.angle:ℝ)^2 else 0)*((Q[b]!:ℝ)/scale) ≤
      ((binCosts s p b Q).markedCutoff:ℝ) := by
  let p := (occupationPole a).natAbs
  let r := max 1 (s.lower-1-(b:ℚ)/4)
  let W := (radialKernel s (p:ℤ) 1:ℝ)
  let v := (Q[b]!:ℝ)/scale
  have hr : (r:ℝ) = occupationLength ((s.lower:ℝ)-1) b := by simp [r,occupationLength]
  have hW : 0 ≤ W := (Rat.cast_nonneg (K:=ℝ)).mpr (occupation_rounded_nonneg s (p:ℤ) 1)
  have hv : 0 ≤ v := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hw : 0 ≤ (regularWeight r:ℝ) := (Rat.cast_nonneg (K:=ℝ)).mpr
    (occupation_regular_weight_nonneg (show 0 < r from zero_lt_one.trans_le (le_max_left ..)))
  have hstar := occupation_star_le_gap s a (r-1/(s.minCutoff:ℚ))
  have heq : ((r-1/(s.minCutoff:ℚ):ℚ):ℝ)=(r:ℝ)-1/(s.minCutoff:ℝ) := by push_cast; rfl
  rw [heq] at hstar
  have hm : (tickValue (2*Q[b]!):ℝ)=2*v := by simp [tickValue,v]; ring
  dsimp only
  by_cases hb : b ≤ s.lastMarked
  · simp only [binCosts,if_pos hb,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,hm]
    rw [←hr,←occupation_regular_weight_cast]
    let t := (2*W*(regularWeight r:ℝ)*v)/(s.angle:ℝ)^2
    have ht : 0 ≤ t := by dsimp only [t]; positivity
    apply le_trans _ ((mul_le_mul_of_nonneg_left hstar ht).trans_eq ?_)
    · apply le_of_eq
      dsimp only [t,v,W,p,r]
      ring
    · dsimp only [t,v,W,p,r]
      ring
  · simp only [binCosts,if_neg hb,Rat.cast_zero,mul_zero,zero_mul,le_refl]

#print axioms occupation_mark_bin_tick
end OpenMathResearch.LongCycleExcedances
