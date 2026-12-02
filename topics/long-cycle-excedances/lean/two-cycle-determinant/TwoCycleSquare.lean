import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset

/-- Both factors approximate the same principal cosine. Their product
is bounded from below without a sign assumption on either factor. -/
theorem two_cycle_product_lower {x y c T V : ℝ}
    (hx : |x-c| ≤ T) (hy : |y-c| ≤ V) :
    -(T+V)^2/2 ≤ 2*x*y := by
  have hxy : |x-y| ≤ T+V := (abs_sub_le x c y).trans
    (add_le_add hx (by rwa [abs_sub_comm c y]))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hxy 2
  rw [sq_abs] at hsq
  nlinarith only [hsq,sq_nonneg (x+y)]

/-- Quantitative signed determinant after distinguishing one label in
a permutation with at most two cycles. The last term charges the new
admissible companion that only the successor has. -/
theorem two_cycle_square_margin {ι : Type*} (I : Finset ι)
    (w a b c : ι → ℝ) {center boundary : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (hW : ∑ i ∈ I, w i ≤ 1)
    (ha : ∀ i ∈ I, |a i-c i| ≤ 1/4)
    (hb : ∀ i ∈ I, |b i-c i| ≤ 7/10)
    (hp : 24/25 ≤ center) (hboundary : boundary ≤ 5/12) :
    1/12 < center + (∑ i ∈ I, 2*w i*a i*b i) - boundary := by
  have term (i) (hi : i ∈ I) := mul_le_mul_of_nonneg_left
    (two_cycle_product_lower (ha i hi) (hb i hi)) (hw i hi)
  have mass : (-(19/20:ℝ)^2/2)*(∑ i ∈ I, w i) ≤ ∑ i ∈ I, 2*w i*a i*b i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    linarith only [term i hi]
  nlinarith only [mass,hW,hp,hboundary]

#print axioms two_cycle_product_lower
#print axioms two_cycle_square_margin
end OpenMathResearch.LongCycleExcedances
