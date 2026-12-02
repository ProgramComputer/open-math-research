import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset

/-- A rational majorant for the odd-pole radius, with degree d equal to
32 for companion cycles and 96 for the isolated old cycle. -/
def twoCycleKernel (d : ℕ) (p : ℝ) : ℝ := (160/(159+p^2))^d

private theorem kernel_tail {d : ℕ} (hd : 3 ≤ d) (i : ℕ) :
    let p := 13+2*(i:ℝ)
    p*twoCycleKernel d p ≤ (13^3*twoCycleKernel d 13)*
      (1/((i:ℝ)+1)-1/((i:ℝ)+2)) := by
  let p : ℝ := 13+2*(i:ℝ)
  have hi := Nat.cast_nonneg (α:=ℝ) i
  have hp : 13 ≤ p := by dsimp only [p]; linarith
  have hp₀ : 0 < p := by linarith
  have hc : 160/(159+p^2) ≤ (160/(159+(13:ℝ)^2))*(13/p) := by
    apply (div_le_iff₀ (by positivity)).mpr
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 13*p-159 by linarith)]
  have hn : 0 ≤ 13/p := by positivity
  have hone : 13/p ≤ 1 := (div_le_one hp₀).mpr hp
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 160/(159+p^2)) hc d
  rw [mul_pow] at hpow
  have hdrop : (13/p)^d ≤ (13/p)^3 := pow_le_pow_of_le_one hn hone hd
  have hsum : (1:ℝ)/p^2 ≤ 1/((i:ℝ)+1)-1/((i:ℝ)+2) := by
    rw [show 1/((i:ℝ)+1)-1/((i:ℝ)+2) = 1/(((i:ℝ)+1)*((i:ℝ)+2)) by field_simp; ring]
    apply one_div_le_one_div_of_le (by positivity)
    dsimp only [p]
    nlinarith only [hi,sq_nonneg (i:ℝ)]
  change p*twoCycleKernel d p ≤ _
  calc
    _ ≤ p*((160/(159+(13:ℝ)^2))^d*(13/p)^3) := by
      exact mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_left hdrop (by positivity))) hp₀.le
    _ = (13^3*twoCycleKernel d 13)*(1/p^2) := by unfold twoCycleKernel; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by unfold twoCycleKernel; positivity)

theorem two_cycle_kernel_tail_sum {d : ℕ} (hd : 3 ≤ d) (M : ℕ) :
    (∑ i ∈ range M, (13+2*(i:ℝ))*twoCycleKernel d (13+2*(i:ℝ))) ≤ 13^3*twoCycleKernel d 13 := by
  have telescopes (N : ℕ) :
      ∑ i ∈ range N, (1/((i:ℝ)+1)-1/((i:ℝ)+2)) = 1-1/((N:ℝ)+1) := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [sum_range_succ,ih,Nat.cast_succ]
      ring
  apply (sum_le_sum (fun i (_ : i ∈ range M) => kernel_tail hd i)).trans
  rw [←mul_sum,telescopes]
  exact (mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity)) (by unfold twoCycleKernel; positivity)).trans_eq (mul_one _)

def twoCycleKernelHead (d : ℕ) (weighted : Bool) : ℚ :=
  ∑ i ∈ range 5, let p : ℚ := 3+2*(i:ℚ)
    (if weighted then p else 1)*(160/(159+p^2))^d

theorem two_cycle_kernel_scalar_checks :
    twoCycleKernelHead 32 false+13^3*(160/(159+(13:ℚ)^2))^32 < 1/4 ∧
    twoCycleKernelHead 32 true+13^3*(160/(159+(13:ℚ)^2))^32 < 7/10 ∧
    twoCycleKernelHead 96 true+13^3*(160/(159+(13:ℚ)^2))^96 < 1/25 := by
  decide +kernel


/-- The estimates hold for each finite prefix, including prefixes shorter
than the exact five-term head. -/
theorem two_cycle_kernel_prefix {d : ℕ} (hd : 3 ≤ d) (weighted : Bool) (N : ℕ) :
    (∑ i ∈ range N, let p := 3+2*(i:ℝ)
      (if weighted then p else 1)*twoCycleKernel d p) ≤
    (twoCycleKernelHead d weighted:ℝ) + 13^3*twoCycleKernel d 13 := by
  let f (i : ℕ) := (if weighted then 3+2*(i:ℝ) else 1)*twoCycleKernel d (3+2*(i:ℝ))
  have hpos (i : ℕ) : 0 ≤ f i := by
    dsimp only [f,twoCycleKernel]
    split <;> positivity
  have hhead : (∑ i ∈ range 5, f i) = (twoCycleKernelHead d weighted:ℝ) := by
    unfold twoCycleKernelHead
    rw [Rat.cast_sum]
    apply sum_congr rfl
    intro i _
    cases weighted <;> simp [f,twoCycleKernel]
  have htail : (∑ i ∈ range N, f (5+i)) ≤ 13^3*twoCycleKernel d 13 := by
    apply le_trans _ (two_cycle_kernel_tail_sum hd N)
    apply sum_le_sum
    intro i _
    dsimp only [f]
    rw [show 3+2*((5+i:ℕ):ℝ) = 13+2*(i:ℝ) by push_cast; ring]
    apply mul_le_mul_of_nonneg_right _ (by unfold twoCycleKernel; positivity)
    cases weighted <;> simp
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  change (∑ i ∈ range N, f i) ≤ _
  apply (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : N ≤ 5+N))
    (fun i _ _ => hpos i)).trans
  rw [sum_range_add,hhead]
  exact add_le_add_right htail _

#print axioms two_cycle_kernel_prefix

#print axioms two_cycle_kernel_tail_sum
#print axioms two_cycle_kernel_scalar_checks
end OpenMathResearch.LongCycleExcedances
