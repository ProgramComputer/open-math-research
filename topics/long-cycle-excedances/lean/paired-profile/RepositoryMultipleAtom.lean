import AtomWindowAggregate

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real CycleProbability

def atomMultipleHeadEstimate (slab : Fin 9) (lower : ℕ) (q : ℕ→ℕ) :=
  let upper := linearSlabX slab
  let A₀ : ℝ := linearSlabLower slab
  ∑ b ∈ range 241, if 4*(lower-1) < b ∧ b+5 ≤ 5*upper then
    A₀*upper/(6/5)*(((q b:ℝ)-(linearSlabTable slab b:ℝ))/linearScale)*
      zerothMomentBound (valueShape lower upper b) 31 else 0

/-- The complete scaled cutoff error arising from at least two occupied
primitives. The exact residual is taken before bounding its coefficient. -/
def finiteMultipleAtom (k t : ℕ) (θ : ℝ) (A : Finset ℤ) : ℝ :=
  ∑ a ∈ A, ‖occupiedMultipleResidual k t θ A a‖*
    ‖(pairedPoleDenom (cos θ) (sin θ) a)⁻¹‖^k/sin θ

/-- Bound the cutoff head using independent upper aspects for the angular kernel and for support. -/
def atomMultipleHeadEstimateWithKernel (slab : Fin 9) (lower kernelUpper upper : ℕ) (q : ℕ→ℕ) : ℝ :=
  let A₀ : ℝ := linearSlabLower slab
  ∑ b ∈ range 241, if 4*(lower-1) < b ∧ b+5 ≤ 5*upper then
    A₀*upper/(6/5)*(((q b:ℝ)-(linearSlabTable slab b:ℝ))/linearScale)*
      zerothMomentBound (valueShape lower kernelUpper b) 31 else 0

/-- The cutoff head uses the true upper aspect for support and its prefactor
and the supplied envelope slab for the old angular moment table. -/
def atomMultipleHeadEstimateOnRange (slab : Fin 9) (lower upper : ℕ) (q : ℕ→ℕ) : ℝ :=
  let A₀ : ℝ := linearSlabLower slab
  ∑ b ∈ range 241, if 4*(lower-1) < b ∧ b+5 ≤ 5*upper then
    A₀*upper/(6/5)*(((q b:ℝ)-(linearSlabTable slab b:ℝ))/linearScale)*
      zerothMomentBound (valueShape lower (linearSlabX slab) b) 31 else 0

theorem multiple_atom_slab_head_on_range_of_virtual_size_with_kernel (slab : Fin 9) {k n lower kernelUpper upper t : ℕ} {d : ℕ→ℝ} (hd : Spec k d)
    (hNv : 10000 ≤ linearSlabX slab*k) (hbelow : upper ≤ kernelUpper) (habove : kernelUpper ≤ linearSlabX slab) (hnX : n ≤ upper*k) (hl : 0 < lower) (hlo : lower*k ≤ n)
    (he : t+k=n+1) {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2)
    {uCap : ℝ} (huCap : (linearSlabLower slab:ℝ)/((k:ℝ)*sin θ) ≤ uCap)
    (A : Finset ℤ) (q : ℕ→ℕ) (hq : q 0=linearScale)
    (hrec : ∀ m < 240, ∑ ij ∈ antidiagonal m,
      (ij.1+1)*linearSlabTable slab (ij.1+1)*q ij.2 ≤ (m+1)*q (m+1)*linearScale) :
    finiteMultipleAtom k t θ A ≤ uCap * atomMultipleHeadEstimateWithKernel slab lower kernelUpper upper q := by
  have hx : kernelUpper ≤ 48 := habove.trans (by fin_cases slab <;> norm_num [linearSlabX])
  have hu : 0 < kernelUpper := by
    by_contra! h
    have hz : upper = 0 := by omega
    have hnz : n ≤ 0 := by simpa only [hz,zero_mul] using hnX
    have hk : 0 < k := by
      by_contra! hk
      simp [show k = 0 by omega] at hNv
    exact (Nat.not_lt_of_ge (hlo.trans hnz)) (Nat.mul_pos hl hk)
  have hA : 0 < (linearSlabLower slab:ℝ) := by fin_cases slab <;> norm_num [linearSlabLower,linearSlabQuarter]
  have hcap : 0 ≤ uCap :=
    (div_nonneg hA.le (mul_nonneg (Nat.cast_nonneg k) hS.le)).trans huCap
  apply (sum_le_sum (s:=A) (fun a _ => atom_multiple_one_pole_on_range_of_virtual_size_with_kernel slab hd hNv hbelow habove hnX hl hlo he hS hU huCap A a q hq hrec)).trans
  rw [←mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ hcap
  unfold atomMultipleHeadEstimateWithKernel
  dsimp only
  apply sum_le_sum
  intro b hb
  by_cases h : 4*(lower-1) < b ∧ b+5 ≤ 5*upper
  · simp only [atomMultiplePoleBudgetOnRange,if_pos h]
    rw [←mul_sum]
    let c := valueShape lower kernelUpper b
    have hfrac : 1/48 ≤ valueBinFraction lower kernelUpper b :=
      (one_div_le_one_div_of_le (by exact_mod_cast hu : (0:ℝ) < kernelUpper) (by exact_mod_cast hx : (kernelUpper:ℝ) ≤ 48)).trans
        (le_max_left ..)
    have hc : (1/7680:ℝ) ≤ c := by dsimp [c,valueShape]; linarith
    have hg : 1 ≤ 3*c*(2*((31:ℕ):ℝ)+1)^2 := by norm_num; linarith
    have hg₀ := rounded_gap_nonnegative (by decide : 0 < linearScale) _ q hq hrec
      (show 0 < b by omega) (show b ≤ 240 by have := mem_range.mp hb; omega)
    have hgap : 0 ≤ (q b:ℝ)-(linearSlabTable slab b:ℝ) := sub_nonneg.mpr (by exact_mod_cast hg₀)
    exact mul_le_mul_of_nonneg_left (all_pole_zeroth_moment (by linarith : 0 < c) 31 hg A)
      (mul_nonneg (by positivity) (div_nonneg hgap (by positivity)))
  · simp [atomMultiplePoleBudgetOnRange,h]

theorem multiple_atom_slab_head_on_range_of_virtual_size (slab : Fin 9) {k n lower upper t : ℕ} {d : ℕ→ℝ} (hd : Spec k d)
    (hNv : 10000 ≤ linearSlabX slab*k) (hupper : upper ≤ linearSlabX slab) (hnX : n ≤ upper*k) (hl : 0 < lower) (hlo : lower*k ≤ n)
    (he : t+k=n+1) {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2)
    {uCap : ℝ} (huCap : (linearSlabLower slab:ℝ)/((k:ℝ)*sin θ) ≤ uCap)
    (A : Finset ℤ) (q : ℕ→ℕ) (hq : q 0=linearScale)
    (hrec : ∀ m < 240, ∑ ij ∈ antidiagonal m,
      (ij.1+1)*linearSlabTable slab (ij.1+1)*q ij.2 ≤ (m+1)*q (m+1)*linearScale) :
    finiteMultipleAtom k t θ A ≤ uCap * atomMultipleHeadEstimateOnRange slab lower upper q :=
  multiple_atom_slab_head_on_range_of_virtual_size_with_kernel slab hd hNv hupper le_rfl hnX hl hlo he hS hU huCap A q hq hrec

theorem multiple_atom_slab_head_on_range (slab : Fin 9) {k n lower upper t : ℕ} {d : ℕ→ℝ} (hd : Spec k d)
    (hn : 10000 ≤ n) (hupper : upper ≤ linearSlabX slab) (hnX : n ≤ upper*k) (hl : 0 < lower) (hlo : lower*k ≤ n)
    (he : t+k=n+1) {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2)
    {uCap : ℝ} (huCap : (linearSlabLower slab:ℝ)/((k:ℝ)*sin θ) ≤ uCap)
    (A : Finset ℤ) (q : ℕ→ℕ) (hq : q 0=linearScale)
    (hrec : ∀ m < 240, ∑ ij ∈ antidiagonal m,
      (ij.1+1)*linearSlabTable slab (ij.1+1)*q ij.2 ≤ (m+1)*q (m+1)*linearScale) :
    finiteMultipleAtom k t θ A ≤ uCap * atomMultipleHeadEstimateOnRange slab lower upper q :=
  multiple_atom_slab_head_on_range_of_virtual_size slab hd (hn.trans (hnX.trans (Nat.mul_le_mul_right k hupper))) hupper hnX hl hlo he hS hU huCap A q hq hrec

theorem multiple_atom_slab_head_of_virtual_size (slab : Fin 9) {k n lower t : ℕ} {d : ℕ→ℝ} (hd : Spec k d)
    (hNv : 10000 ≤ linearSlabX slab*k) (hnX : n ≤ linearSlabX slab*k) (hl : 0 < lower) (hlo : lower*k ≤ n)
    (he : t+k=n+1) {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2)
    (A : Finset ℤ) (q : ℕ→ℕ) (hq : q 0=linearScale)
    (hrec : ∀ m < 240, ∑ ij ∈ antidiagonal m,
      (ij.1+1)*linearSlabTable slab (ij.1+1)*q ij.2 ≤ (m+1)*q (m+1)*linearScale) :
    finiteMultipleAtom k t θ A ≤ atomMultipleHeadEstimate slab lower q := by
  have hKS : 0 < (k:ℝ)*sin θ := by
    have hk : 0 < k := by
      by_contra! hk
      simp [show k = 0 by omega] at hNv
    positivity
  have hu := (div_le_one hKS).mpr (linearSlabInputs slab hNv le_rfl hS (cutoff_virtual_angle slab hnX hU)).2
  simpa only [atomMultipleHeadEstimateOnRange, atomMultipleHeadEstimate, one_mul] using
    multiple_atom_slab_head_on_range_of_virtual_size slab hd hNv le_rfl hnX hl hlo he hS hU hu A q hq hrec

theorem multiple_atom_slab_head (slab : Fin 9) {k n lower t : ℕ} {d : ℕ→ℝ} (hd : Spec k d)
    (hn : 10000 ≤ n) (hnX : n ≤ linearSlabX slab*k) (hl : 0 < lower) (hlo : lower*k ≤ n)
    (he : t+k=n+1) {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2)
    (A : Finset ℤ) (q : ℕ→ℕ) (hq : q 0=linearScale)
    (hrec : ∀ m < 240, ∑ ij ∈ antidiagonal m,
      (ij.1+1)*linearSlabTable slab (ij.1+1)*q ij.2 ≤ (m+1)*q (m+1)*linearScale) :
    finiteMultipleAtom k t θ A ≤ atomMultipleHeadEstimate slab lower q :=
  multiple_atom_slab_head_of_virtual_size slab hd (hn.trans hnX) hnX hl hlo he hS hU A q hq hrec

private theorem angle_lower_of_true_upper {n k upper : ℕ} (hupper : 0 < upper)
    (hn : 10000 ≤ n) (hnX : n ≤ upper*k) {θ A : ℝ} (hS : 0 < sin θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) (hA : 0 ≤ A) (hAu : (A*(upper:ℝ))^2 ≤ 12000) :
    A ≤ (k:ℝ)*sin θ := by
  have hu : (0:ℝ) < upper := by exact_mod_cast hupper
  have hnX' : (n:ℝ) ≤ (upper:ℝ)*(k:ℝ) := by exact_mod_cast hnX
  have hn' : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have hnsq : (12000:ℝ) ≤ (n:ℝ)^2*sin θ^2 := by
    have h := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg n)
    nlinarith only [h,hn']
  have hsq : (n:ℝ)^2*sin θ^2 ≤ ((upper:ℝ)*(k:ℝ)*sin θ)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hnX' 2) (sq_nonneg _)
  have ht := (sq_le_sq₀ (mul_nonneg hA hu.le)
    (by positivity : 0 ≤ (upper:ℝ)*(k:ℝ)*sin θ)).mp (hAu.trans (hnsq.trans hsq))
  apply le_of_mul_le_mul_right _ hu
  convert ht using 1 <;> ring

/-- The extra factor of the nonlinear cutoff bound is at most one half or
73/109 in the two smaller aspect ranges. Both ranges use the upper-six envelope. -/
theorem slab_zero_atom_scale {n k upper : ℕ} (hu : upper = 3 ∨ upper = 4)
    (hn : 10000 ≤ n) (hnX : n ≤ upper*k) {θ : ℝ} (hS : 0 < sin θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) :
    (linearSlabLower 0:ℝ)/((k:ℝ)*sin θ) ≤ if upper = 3 then 1/2 else 73/109 := by
  rcases hu with rfl | rfl
  · have hA := angle_lower_of_true_upper (upper := 3) (A := 73/2) (by decide) hn hnX hS hU
      (by norm_num) (by norm_num)
    have hpos : 0 < (k:ℝ)*sin θ := (by norm_num : (0:ℝ) < 73/2).trans_le hA
    apply (div_le_iff₀ hpos).2
    norm_num [linearSlabLower,linearSlabQuarter]
    linarith only [hA]
  · have hA := angle_lower_of_true_upper (upper := 4) (A := 109/4) (by decide) hn hnX hS hU
      (by norm_num) (by norm_num)
    have hpos : 0 < (k:ℝ)*sin θ := (by norm_num : (0:ℝ) < 109/4).trans_le hA
    apply (div_le_iff₀ hpos).2
    norm_num [linearSlabLower,linearSlabQuarter]
    linarith only [hA]

#print axioms multiple_atom_slab_head_on_range_of_virtual_size
#print axioms multiple_atom_slab_head_of_virtual_size
#print axioms slab_zero_atom_scale
#print axioms multiple_atom_slab_head_on_range
#print axioms multiple_atom_slab_head
end OpenMathResearch.LongCycleExcedances
