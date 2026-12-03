import OccupationCostFold
import OccupationInstance

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability OccupationCertificate

theorem occupation_row_kernel_tick (s : Slab) (a : ℤ) (b : ℕ) :
    occupationRowKernel s.exponent s.load s.upper s.lower a b ≤
      (radialKernel s ((occupationPole a).natAbs:ℤ)
        (if b=0 then s.upper else max 1 (s.lower-(b:ℚ)/4)):ℝ) := by
  by_cases h : b=0
  · simpa only [occupationRowKernel,if_pos h] using occupation_kernel_le_pos_tick s a s.upper
  · simpa only [occupationRowKernel,if_neg h,occupation_rounded_length] using
      occupation_kernel_le_pos_tick s a (max 1 (s.lower-(b:ℚ)/4))

/-- One retained sign of the odd pole uses one half of its paired table
entry. The constant bin and the true radial factor are both included. -/
theorem occupation_head_bin_caps {s : Slab} {n k : ℕ} {θ : ℝ} (h : OccupationInstance s k n θ)
    (q : Array ℕ) (a : ℤ) (b : ℕ) :
    let p := (occupationPole a).natAbs
    let v := (q[b]!:ℝ)/scale
    let g := occupationLength s.lower b
    let W := occupationRowKernel s.exponent s.load s.upper s.lower a b
    let B := binCosts s p b q
    (p=1 → 2*(if b=0 then 0 else max (occupationProb s.minCutoff) (1/g))*v ≤ (B.principal:ℝ)) ∧
      (1<p → 2*(max (occupationProb s.minCutoff) (1/g)*|primitiveOddNumber a| * W)*v ≤ (B.farValue:ℝ)) ∧
      2*(occupationRegWeight g*W/s.angle)*v ≤ (B.regularJump:ℝ) := by
  let p := (occupationPole a).natAbs
  let g := occupationLength s.lower b
  let pr := max (occupationProb s.minCutoff) (1/g)
  let w := occupationRowKernel s.exponent s.load s.upper s.lower a b
  let W := radialKernel s (p:ℤ) (if b=0 then s.upper else max 1 (s.lower-(b:ℚ)/4))
  let v := (q[b]!:ℝ)/scale
  obtain ⟨_,_,_,_,_,hA,_⟩ := h.constants
  have hW : w ≤ (W:ℝ) := occupation_row_kernel_tick s a b
  have hpr : 0 ≤ pr := (one_div_pos.mpr (occupation_length_pos ..)).le.trans (le_max_right ..)
  have hv : 0 ≤ v := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hr : 0 ≤ occupationRegWeight g := (occupation_regular_weight_pos (occupation_length_pos ..)).le
  have hm : (tickValue (2*q[b]!):ℝ)=2*v := by simp [tickValue,v]; ring
  have hprob : ((max (probability s.minCutoff) (1/max 1 (s.lower-(b:ℚ)/4)):ℚ):ℝ)=pr := by
    rw [Rat.cast_max,Rat.cast_div,Rat.cast_one,occupation_prob_cast,occupation_rounded_length]
  have hreg : (regularWeight (max 1 (s.lower-(b:ℚ)/4)):ℝ)=occupationRegWeight g := by
    rw [occupation_regular_weight_cast,occupation_rounded_length]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro hp
    by_cases hb : b=0
    · simp [binCosts,hb]
    · simp only [binCosts,if_pos (And.intro hp hb),if_neg hb,Rat.cast_mul,hm,hprob]
      change 2*pr*v ≤ 2*v*pr
      exact le_of_eq (by ring)
  · intro hp
    simp only [binCosts,if_pos hp,Rat.cast_mul,Rat.cast_natCast,hm,hprob]
    rw [occupation_abs_argument]
    change 2*(pr*(p:ℝ)*w)*v ≤ 2*v*(p:ℝ)*(W:ℝ)*pr
    calc
      _ = (2*v*(p:ℝ)*pr)*w := by ring
      _ ≤ (2*v*(p:ℝ)*pr)*(W:ℝ) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ = _ := by ring
  · dsimp only [binCosts]
    rw [Rat.cast_div,Rat.cast_mul,Rat.cast_mul,hm,hreg]
    change 2*(occupationRegWeight g*w/(s.angle:ℝ))*v ≤ 2*v*occupationRegWeight g*(W:ℝ)/(s.angle:ℝ)
    calc
      _ = (2*v*occupationRegWeight g/(s.angle:ℝ))*w := by ring
      _ ≤ (2*v*occupationRegWeight g/(s.angle:ℝ))*(W:ℝ) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ = _ := by ring

#print axioms occupation_head_bin_caps
end OpenMathResearch.LongCycleExcedances
