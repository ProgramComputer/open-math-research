import AtomMultipleBudget

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real Polynomial CycleProbability

theorem literal_multiple_at_nonnegative (k n b t : ℕ) (θ : ℝ) (A : Finset ℤ) (a : ℤ) :
    0 ≤ literalMultipleAt k n b t θ A a := by
  exact marked_multiple_nonnegative (A.erase a) k (n+1)
    (fun v s => ‖PowerSeries.coeff (R := ℂ) s (occupiedPrimitive k (cos θ) (sin θ) a v)‖)
    (fun _ _ _ => norm_nonneg _) b t

def atomMultipleWeight (k b n t : ℕ) (θ : ℝ) (A : Finset ℤ) (a : ℤ) : ℝ :=
  literalMultipleAt k n b t θ A a*
    ‖(pairedPoleDenom (cos θ) (sin θ) a)⁻¹‖^k /sin θ

def atomMultiplePoleBudget (lower upper b : ℕ) (A₀ : ℝ) (q l : ℕ→ℕ) (a : ℤ) : ℝ :=
  if 4*(lower-1) < b ∧ b+5 ≤ 5*upper then
    A₀*upper/(6/5)*(((q b:ℝ)-(l b:ℝ))/linearScale)*valueKernel lower upper b a else 0

/-- Use the true upper aspect for degree support and the angular prefactor,
while retaining the existing slab shape in the pole kernel. -/
def atomMultiplePoleBudgetOnRange
    (lower kernelUpper upper b : ℕ) (A₀ : ℝ) (q l : ℕ→ℕ) (a : ℤ) : ℝ :=
  if 4*(lower-1) < b ∧ b+5 ≤ 5*upper then
    A₀*upper/(6/5)*(((q b:ℝ)-(l b:ℝ))/linearScale)*
      valueKernel lower kernelUpper b a else 0

theorem atom_multiple_bin_on_range_of_virtual_size_with_kernel (slab : Fin 9) {k n lower kernelUpper upper b t : ℕ} {d : ℕ→ℝ} (hd : Spec k d)
    (hNv : 10000 ≤ linearSlabX slab*k) (hbelow : upper ≤ kernelUpper) (habove : kernelUpper ≤ linearSlabX slab) (hnX : n ≤ upper*k) (hl : 0 < lower) (hlo : lower*k ≤ n)
    (he : t+k=n+1) {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2) {uCap : ℝ}
    (huCap : (linearSlabLower slab:ℝ)/((k:ℝ)*sin θ) ≤ uCap)
    (A : Finset ℤ) (a : ℤ) (q : ℕ→ℕ) (hq : q 0=linearScale)
    (hrec : ∀ m < 240, ∑ ij ∈ antidiagonal m,
      (ij.1+1)*linearSlabTable slab (ij.1+1)*q ij.2 ≤ (m+1)*q (m+1)*linearScale) :
    atomMultipleWeight k b n t θ A a ≤
      uCap * atomMultiplePoleBudgetOnRange lower kernelUpper upper b (linearSlabLower slab) q (linearSlabTable slab) a := by
  let A₀ : ℝ := linearSlabLower slab
  let gap := ((q b:ℝ)-(linearSlabTable slab b:ℝ))/linearScale
  let u := A₀/((k:ℝ)*sin θ)
  have hx : linearSlabX slab ≤ 48 := by fin_cases slab <;> norm_num [linearSlabX]
  have hnSlab := hnX.trans (Nat.mul_le_mul_right k (hbelow.trans habove))
  have hk : 192 ≤ k := by have := hNv.trans (Nat.mul_le_mul_right k hx); omega
  have hA : 0 < A₀ := by dsimp [A₀]; fin_cases slab <;> norm_num [linearSlabLower,linearSlabQuarter]
  have hKS : 0 < (k:ℝ)*sin θ := by positivity
  have hu : 0 < u := div_pos hA hKS
  have hcap : 0 ≤ uCap := hu.le.trans huCap
  by_cases hm : 4*(lower-1) < b ∧ b+5 ≤ 5*upper
  · rw [atomMultiplePoleBudgetOnRange,if_pos hm]
    have hbin := literal_multiple_scaled_square_bound_of_virtual_size slab hd hNv hnSlab hS hU A a t q hq hrec
      (show 0 < b by omega) (by omega)
    have hgap : 0 ≤ gap := nonneg_of_mul_nonneg_right
      ((literal_multiple_at_nonnegative k n b t θ A a).trans hbin) (sq_pos_of_pos hu)
    let ρ := valueKernel lower kernelUpper b a
    have hρ : 0 ≤ ρ := inv_nonneg.mpr (Even.pow_nonneg (by decide : Even 96) _)
    by_cases hsupp : 4*t ≤ k*b ∧ k*b ≤ 5*t
    · have hker := atom_kernel_on_bin hk hl hlo (hnX.trans (Nat.mul_le_mul_right k hbelow)) he hsupp.1 hS hU a
      have hscale := atom_angle_scale (by omega : 0 < k) hnX hS hA.le
        (by norm_num : (0:ℝ) < 6/5) hU
      unfold atomMultipleWeight
      calc
        _ ≤ (u^2*gap)*ρ/sin θ := div_le_div_of_nonneg_right
          (mul_le_mul hbin hker (by positivity) (mul_nonneg (sq_nonneg u) hgap)) hS.le
        _ = u*((u/sin θ)*gap*ρ) := by ring
        _ ≤ u*(A₀*upper/(6/5)*gap*ρ) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscale hgap) hρ) hu.le
        _ ≤ _ := mul_le_mul_of_nonneg_right huCap
          (mul_nonneg (mul_nonneg (by positivity) hgap) hρ)
    · have hzero := literal_multiple_support A (by omega : 0 < k) (n+1) (cos θ) (sin θ) a hsupp
      change literalMultipleAt k n b t θ A a=0 at hzero
      rw [atomMultipleWeight,hzero,zero_mul,zero_div]
      exact mul_nonneg hcap (mul_nonneg (mul_nonneg (by positivity) hgap) hρ)
  · have hsupp : ¬(4*t ≤ k*b ∧ k*b ≤ 5*t) :=
      fun h => hm (atom_bin_interval (by omega : 5 < k) hl hlo hnX he h.1 h.2)
    have hzero := literal_multiple_support A (by omega : 0 < k) (n+1) (cos θ) (sin θ) a hsupp
    change literalMultipleAt k n b t θ A a=0 at hzero
    rw [atomMultipleWeight,hzero,zero_mul,zero_div,atomMultiplePoleBudgetOnRange,if_neg hm,mul_zero]

theorem atom_multiple_bin_on_range_of_virtual_size (slab : Fin 9) {k n lower upper b t : ℕ} {d : ℕ→ℝ} (hd : Spec k d)
    (hNv : 10000 ≤ linearSlabX slab*k) (hupper : upper ≤ linearSlabX slab) (hnX : n ≤ upper*k) (hl : 0 < lower) (hlo : lower*k ≤ n)
    (he : t+k=n+1) {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2) {uCap : ℝ}
    (huCap : (linearSlabLower slab:ℝ)/((k:ℝ)*sin θ) ≤ uCap)
    (A : Finset ℤ) (a : ℤ) (q : ℕ→ℕ) (hq : q 0=linearScale)
    (hrec : ∀ m < 240, ∑ ij ∈ antidiagonal m,
      (ij.1+1)*linearSlabTable slab (ij.1+1)*q ij.2 ≤ (m+1)*q (m+1)*linearScale) :
    atomMultipleWeight k b n t θ A a ≤
      uCap * atomMultiplePoleBudgetOnRange lower (linearSlabX slab) upper b (linearSlabLower slab) q (linearSlabTable slab) a :=
  atom_multiple_bin_on_range_of_virtual_size_with_kernel slab hd hNv hupper le_rfl hnX hl hlo he hS hU huCap A a q hq hrec

theorem atom_multiple_bin_on_range (slab : Fin 9) {k n lower upper b t : ℕ} {d : ℕ→ℝ} (hd : Spec k d)
    (hn : 10000 ≤ n) (hupper : upper ≤ linearSlabX slab) (hnX : n ≤ upper*k) (hl : 0 < lower) (hlo : lower*k ≤ n)
    (he : t+k=n+1) {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2) {uCap : ℝ}
    (huCap : (linearSlabLower slab:ℝ)/((k:ℝ)*sin θ) ≤ uCap)
    (A : Finset ℤ) (a : ℤ) (q : ℕ→ℕ) (hq : q 0=linearScale)
    (hrec : ∀ m < 240, ∑ ij ∈ antidiagonal m,
      (ij.1+1)*linearSlabTable slab (ij.1+1)*q ij.2 ≤ (m+1)*q (m+1)*linearScale) :
    atomMultipleWeight k b n t θ A a ≤
      uCap * atomMultiplePoleBudgetOnRange lower (linearSlabX slab) upper b (linearSlabLower slab) q (linearSlabTable slab) a :=
  atom_multiple_bin_on_range_of_virtual_size slab hd (hn.trans (hnX.trans (Nat.mul_le_mul_right k hupper))) hupper hnX hl hlo he hS hU huCap A a q hq hrec

theorem atom_multiple_bin (slab : Fin 9) {k n lower b t : ℕ} {d : ℕ→ℝ} (hd : Spec k d)
    (hn : 10000 ≤ n) (hnX : n ≤ linearSlabX slab*k) (hl : 0 < lower) (hlo : lower*k ≤ n)
    (he : t+k=n+1) {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2)
    (A : Finset ℤ) (a : ℤ) (q : ℕ→ℕ) (hq : q 0=linearScale)
    (hrec : ∀ m < 240, ∑ ij ∈ antidiagonal m,
      (ij.1+1)*linearSlabTable slab (ij.1+1)*q ij.2 ≤ (m+1)*q (m+1)*linearScale) :
    atomMultipleWeight k b n t θ A a ≤
      atomMultiplePoleBudget lower (linearSlabX slab) b (linearSlabLower slab) q (linearSlabTable slab) a := by
  have hKS : 0 < (k:ℝ)*sin θ := by
    have hk : 0 < k := by
      by_contra! hk
      simp [show k = 0 by omega] at hnX
      omega
    positivity
  have hu := (div_le_one hKS).mpr (linearSlabInputs slab hn hnX hS hU).2
  simpa only [atomMultiplePoleBudgetOnRange, atomMultiplePoleBudget, one_mul] using
    atom_multiple_bin_on_range slab hd hn le_rfl hnX hl hlo he hS hU hu A a q hq hrec

#print axioms atom_multiple_bin_on_range_of_virtual_size
#print axioms atom_multiple_bin_on_range
#print axioms atom_multiple_bin
end OpenMathResearch.LongCycleExcedances
