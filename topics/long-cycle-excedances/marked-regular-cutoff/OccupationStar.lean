import OccupationTail
import SignedStarEnvelope
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real
open private odd_gap_ge_two from SignedStarEnvelope

theorem occupation_kernel_nonnegative {e : ℕ} {u x g : ℝ} (hu : 0 ≤ u) (hx : 0 < x) (hg : 0 ≤ g)
    (q : ℤ) : 0 ≤ occupationKernel e u x g (primitiveOddNumber q) := by
  have hv : 0 ≤ primitiveOddNumber q^2-1 := sub_nonneg.mpr (by
    simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ))
      (primitive_odd_abs_ge_one q) 2)
  dsimp only [occupationKernel]
  positivity

theorem occupation_kernel_decreasing {e : ℕ} {u x g₀ g : ℝ} (hu : 0 ≤ u) (hx : 0 < x)
    (hg₀ : 0 ≤ g₀) (hg : g₀ ≤ g) (q : ℤ) :
    occupationKernel e u x g (primitiveOddNumber q) ≤ occupationKernel e u x g₀ (primitiveOddNumber q) := by
  have hv : 0 ≤ primitiveOddNumber q^2-1 := sub_nonneg.mpr (by
    simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ))
      (primitive_odd_abs_ge_one q) 2)
  have hbase := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg (mul_nonneg hv hu))
    (by positivity : (0:ℝ) ≤ 2*(e:ℝ)*x)
  dsimp only [occupationKernel]
  apply inv_anti₀ (pow_pos (by positivity) _)
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hbase]) _

/-- Keep the actual distances throughout the finite head; every omitted
factor is at least distance two from its distinguished pole. -/
theorem occupation_finite_star (S H : Finset ℤ) (a : ℤ) (W W₀ : ℤ → ℝ)
    (hpos : ∀ q, 0 ≤ W q) (hmajor : ∀ q, W q ≤ W₀ q) {T : ℝ}
    (htail : ∀ B : Finset ℤ, (∀ q ∈ B, q ∉ H) →
      (∑ q ∈ B, |primitiveOddNumber q| * W₀ q) ≤ T) :
    (∑ q ∈ S.erase a, W q / |primitiveOddNumber q-primitiveOddNumber a|) ≤
      (∑ q ∈ H.erase a, W q / |primitiveOddNumber q-primitiveOddNumber a|)+T/2 := by
  classical
  let f (q : ℤ) := W q / |primitiveOddNumber q-primitiveOddNumber a|
  let A := S.erase a
  let B := A.filter (fun q => q ∉ H)
  have hb (q : ℤ) (hq : q ∈ B) : q ∉ H := (mem_filter.mp hq).2
  have hhead : A.filter (fun q => q ∈ H) ⊆ H.erase a := by
    intro q h
    exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have h₁ : (∑ q ∈ A.filter (fun q => q ∈ H),f q) ≤ ∑ q ∈ H.erase a,f q :=
    sum_le_sum_of_subset_of_nonneg hhead (fun q _ _ => div_nonneg (hpos q) (abs_nonneg _))
  have h₂ : (∑ q ∈ B,f q) ≤ T/2 := by
    apply le_trans _ (div_le_div_of_nonneg_right (htail B hb) (by norm_num : (0:ℝ) ≤ 2))
    rw [sum_div]
    apply sum_le_sum
    intro q hq
    have hqa : q ≠ a := (mem_erase.mp (mem_filter.mp hq).1).1
    have hz : 0 ≤ W₀ q := (hpos q).trans (hmajor q)
    change W q / _ ≤ _
    calc
      _ ≤ W q/2 := div_le_div_of_nonneg_left (hpos q) (by norm_num) (odd_gap_ge_two hqa)
      _ ≤ (|primitiveOddNumber q| * W₀ q)/2 :=
        div_le_div_of_nonneg_right ((hmajor q).trans (le_mul_of_one_le_left hz (primitive_odd_abs_ge_one q)))
          (by norm_num)
  change (∑ q ∈ A,f q) ≤ _
  rw [←sum_filter_add_sum_filter_not A (fun q => q ∈ H) f]
  exact add_le_add h₁ h₂

theorem occupation_physical_tail {e : ℕ} (he : 3 ≤ e) {u x g : ℝ} (hu : 0 ≤ u) (hx : 0 < x)
    (hg : 0 ≤ g) (guard : 1 ≤ u*g/(2*(e:ℝ)*x)*(33^2+1)) (B : Finset ℤ)
    (hout : ∀ q ∈ B, q ∉ signedHead 15) :
    (∑ q ∈ B, |primitiveOddNumber q| * occupationKernel e u x g (primitiveOddNumber q)) ≤
      2*33^3*occupationKernel e u x g 33 := by
  let c := u*g/(2*(e:ℝ)*x)
  have heq (p : ℝ) : occupationKernel e u x g p = occupationTailWeight e c p := by
    unfold occupationKernel occupationTailWeight c
    congr 3
    ring
  simp_rw [heq]
  apply occupation_signed_tail (c:=c) he (by dsimp only [c]; positivity) guard B
  intro q hq
  have hh := hout q hq
  simp only [signedHead,mem_Icc] at hh
  norm_num at hh
  omega

#print axioms occupation_kernel_decreasing
#print axioms occupation_finite_star
#print axioms occupation_physical_tail
end OpenMathResearch.LongCycleExcedances
