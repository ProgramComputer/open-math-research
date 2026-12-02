import TwoCycleMoment
import TwoCyclePower
import TwoCycleFirstMode
import TwoCycleProjection

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset

def twoCycleBudget (d : ℕ) (weighted : Bool) : ℚ :=
  twoCycleKernelHead d weighted + 13^3*(160/(159+(13:ℚ)^2))^d

private theorem positive_mode_physical (θ : ℝ) (i : ℕ) :
    primitiveAngularPole ((i:ℤ)+1) θ = twoCyclePole θ (3+2*(i:ℝ)) := by
  unfold primitiveAngularPole pairedPoleDenom twoCyclePole
  push_cast
  ring_nf

/-- The rational prefix bounds apply with the original angle and degree to
either the plain radial sum or the weighted adjacent error. -/
theorem two_cycle_physical_prefix {n m d : ℕ} (hd : 3 ≤ d) (hm : 2*d ≤ m)
    (hdeg : d*n ≤ 96*m) {θ : ℝ} (hS : 0 < sin θ)
    (hangle : 6/5 ≤ (n:ℝ)*sin θ^2) (weighted : Bool) (N : ℕ) :
    (∑ i ∈ range N, let p := 3+2*(i:ℝ)
      (if weighted then p else 1)*‖twoCyclePole θ p‖^m) ≤ (twoCycleBudget d weighted:ℝ) := by
  have h := two_cycle_kernel_prefix hd weighted N
  apply le_trans _ (h.trans_eq ?_)
  · apply sum_le_sum
    intro i _
    dsimp only
    have hp := two_cycle_power_kernel (by omega : 0 < d) hm hdeg ((i:ℤ)+1) hS hangle
    rw [positive_mode_physical] at hp
    have hid : primitiveOddNumber ((i:ℤ)+1) = 3+2*(i:ℝ) := by
      unfold primitiveOddNumber
      push_cast
      ring
    rw [hid] at hp
    apply mul_le_mul_of_nonneg_left hp
    cases weighted <;> simp
    positivity
  · unfold twoCycleBudget twoCycleKernel
    push_cast
    rfl

theorem two_cycle_budget_margins :
    (twoCycleBudget 32 false:ℝ) ≤ 1/4 ∧ (twoCycleBudget 32 true:ℝ) ≤ 7/10 ∧
    (twoCycleBudget 96 true:ℝ) ≤ 1/25 := by
  obtain ⟨h₀,h₁,h₂⟩ := two_cycle_kernel_scalar_checks
  change twoCycleBudget 32 false < 1/4 at h₀
  change twoCycleBudget 32 true < 7/10 at h₁
  change twoCycleBudget 96 true < 1/25 at h₂
  have castBound {a b : ℚ} (h : a < b) : (a : ℝ) ≤ (b : ℝ) :=
    Rat.cast_le.mpr h.le
  refine ⟨?_,?_,?_⟩
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using castBound h₀
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using castBound h₁
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using castBound h₂

private theorem positive_mode_index (i : ℕ) : 2*((i+1:ℕ):ℝ)+1 = 3+2*(i:ℝ) := by
  push_cast
  ring

/-- Summability and the plain single-cycle cosine estimate are derived
from the same finite kernel ledger. -/
theorem two_cycle_plain_bounds {n m d : ℕ} (hd : 3 ≤ d) (hm : 2*d ≤ m)
    (hdeg : d*n ≤ 96*m) {θ : ℝ} (hS : 0 < sin θ)
    (hangle : 6/5 ≤ (n:ℝ)*sin θ^2) :
    let f := fun i : ℕ => twoCyclePole θ (2*(i:ℝ)+1)^m
    Summable f ∧ |(∑' i, f i).re - cos ((m:ℝ)*θ)| ≤ (twoCycleBudget d false:ℝ) := by
  let f := fun i : ℕ => twoCyclePole θ (2*(i:ℝ)+1)^m
  have htail (N : ℕ) : (∑ i ∈ range N, ‖f (i+1)‖) ≤ (twoCycleBudget d false:ℝ) := by
    simpa only [f,positive_mode_index,norm_pow,Bool.false_eq_true,if_false,one_mul] using
      two_cycle_physical_prefix hd hm hdeg hS hangle false N
  have H := two_cycle_first_mode htail
  have hf₀ : (f 0).re = cos ((m:ℝ)*θ) := by
    simpa only [f,Nat.cast_zero,mul_zero,zero_add,twoCyclePole,Complex.ofReal_one,mul_one] using
      two_cycle_principal_power θ m
  exact ⟨H.1,by simpa only [hf₀] using H.2⟩

#print axioms two_cycle_physical_prefix
#print axioms two_cycle_budget_margins
#print axioms two_cycle_plain_bounds
end OpenMathResearch.LongCycleExcedances
