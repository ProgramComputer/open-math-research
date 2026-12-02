import CoarseOriginalLedger
import IntermediateRegularInputs

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace OpenMathResearch.LongCycleExcedances
open Finset Real CycleProbability
open scoped PowerSeries

def upperFourRadius : ℚ := 69/4

def upperFourLinear : ℕ → ℕ := literalLinearTable 1000 4 upperFourRadius

def upperFourSubtract (i : ℕ) : ℕ :=
  ⌊(coarseScale:ℚ)*rationalDegreeMass 1000 i*(3/4)/upperFourRadius⌋₊

private def upperFourCoarseLinear (i : ℕ) : ℕ :=
  ⌈(coarseScale:ℚ)*rationalDegreeMass 1000 i*(210/256)/upperFourRadius⌉₊

theorem upper_four_linear_zero : upperFourLinear 0 = 0 := by decide

private theorem upper_four_mass_nonneg {i : ℕ} (hi : 4 ≤ i) :
    0 ≤ rationalDegreeMass 1000 i := by
  by_cases ht : i≤8
  · interval_cases i <;> norm_num [rationalDegreeMass,rationalDegreeFloor]
  · simp only [rationalDegreeMass,if_neg (show ¬i<4 by omega),if_neg (show i≠4 by omega),if_neg ht]
    positivity

private theorem upper_four_star_bound :
    linearHead (linearShape 1000 4 4)+linearHalfTail (linearShape 1000 4 4) ≤
      210*(linearScale/256) := by
  decide +kernel

private theorem upper_four_shape_min {i : ℕ} (hi : 4 ≤ i) :
    0 < linearShape 1000 4 4 ∧ linearShape 1000 4 4 ≤ linearShape 1000 i 4 := by
  have hfloor : 1 ≤ rationalDegreeFloor i := by
    by_cases hs : i=4
    · simp [rationalDegreeFloor,hs]
    · simp [rationalDegreeFloor,hs]
      have hh : (4:ℚ) ≤ ((i-1:ℕ):ℚ) := by exact_mod_cast (show 4 ≤ i-1 by omega)
      linarith
  constructor
  · norm_num [linearShape,rationalDegreeFloor]
  · unfold linearShape
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    simpa only [sub_le_sub_iff_right] using
      (by simpa [rationalDegreeFloor] using hfloor : rationalDegreeFloor 4 ≤ rationalDegreeFloor i)

private theorem upper_four_linear_le_coarse (i : ℕ) :
    upperFourLinear i ≤ coarseLift*upperFourCoarseLinear i := by
  by_cases ht : i<4
  · simp [upperFourLinear,literalLinearTable,ht]
  have hi : 4 ≤ i := by omega
  let M := rationalDegreeMass 1000 i
  let c := linearShape 1000 i 4
  have hm : 0 ≤ M := upper_four_mass_nonneg hi
  have hA : 0 < upperFourRadius := by norm_num [upperFourRadius]
  obtain ⟨hc,hcd⟩ := upper_four_shape_min hi
  have hh := (Nat.add_le_add (linear_head_antitone hc.le hcd)
    (linear_half_tail_antitone hc hcd)).trans upper_four_star_bound
  have hhead : ((linearHead c+linearHalfTail c:ℕ):ℚ) ≤ 210*((2:ℚ)^56/256) := by
    have hdv : ((linearScale/256:ℕ):ℚ)=(2:ℚ)^56/256 := by norm_num [linearScale]
    rw [←hdv]
    exact_mod_cast hh
  have hle : M*((linearHead c+linearHalfTail c:ℕ):ℚ)/upperFourRadius ≤
      (2:ℚ)^24*((coarseScale:ℚ)*M*(210/256)/upperFourRadius) := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhead hm) hA.le).trans_eq
    norm_num [coarseScale]
    ring
  unfold upperFourLinear
  rw [literalLinearTable,if_neg ht,Nat.ceil_le]
  change M*((linearHead c+linearHalfTail c:ℕ):ℚ)/upperFourRadius ≤ _
  apply hle.trans
  rw [Nat.cast_mul,coarseLift,Nat.cast_pow,Nat.cast_ofNat,upperFourCoarseLinear]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

private theorem upper_four_coarse_absorbed :
    ∀ i : Fin 241, upperFourCoarseLinear i ≤ coarseLinear 0 i := by
  decide +kernel

/-- The physical upper-four linear bounds fit the already-certified upper-six product recurrence. -/
theorem upper_four_recurrence (m : ℕ) (hm : m < 240) :
    ∑ ij ∈ antidiagonal m,
      (ij.1+1)*upperFourLinear (ij.1+1)*coarseOriginalLedger 0 ij.2 ≤
      (m+1)*coarseOriginalLedger 0 (m+1)*linearScale := by
  refine le_trans ?_ (lift_coarse_recurrence (coarseQLedger_recurrence 0 m hm))
  apply sum_le_sum
  intro ij hij
  have hi : ij.1+1 < 241 := by have := mem_antidiagonal.mp hij; omega
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  exact (upper_four_linear_le_coarse _).trans
    (Nat.mul_le_mul_left _ (upper_four_coarse_absorbed ⟨ij.1+1,hi⟩))

theorem upper_four_subtract_le (i : ℕ) :
    coarseLift*upperFourSubtract i ≤ upperFourLinear i := by
  by_cases ht : i<4
  · simp [upperFourLinear,upperFourSubtract,literalLinearTable,rationalDegreeMass,ht]
  let m := rationalDegreeMass 1000 i
  let c := linearShape 1000 i 4
  have hm : 0 ≤ m := upper_four_mass_nonneg (by omega)
  have hA : 0 < upperFourRadius := by norm_num [upperFourRadius]
  let x := (coarseScale:ℚ)*m*(3/4)/upperFourRadius
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hf : (upperFourSubtract i:ℚ) ≤ x := Nat.floor_le hx
  have hg : (2:ℚ)^24*coarseScale*(3/4) ≤ ((linearHead c+linearHalfTail c:ℕ):ℚ) := by
    rw [show (2:ℚ)^24*coarseScale*(3/4) = ((3*linearScale/4:ℕ):ℚ) by
      norm_num [coarseScale,linearScale]]
    exact_mod_cast (linear_head_lower_two_poles c).trans (Nat.le_add_right _ _)
  have hh : (2:ℚ)^24*x ≤ m*((linearHead c+linearHalfTail c:ℕ):ℚ)/upperFourRadius := by
    calc
      _ = m*((2:ℚ)^24*coarseScale*(3/4))/upperFourRadius := by dsimp only [x]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg hm) hA.le
  have hn := (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℚ)≤2^24)).trans hh
  have hc : m*((linearHead c+linearHalfTail c:ℕ):ℚ)/upperFourRadius ≤ (upperFourLinear i:ℚ) := by
    unfold upperFourLinear literalLinearTable
    rw [if_neg ht]
    exact Nat.le_ceil _
  change 2^24*upperFourSubtract i ≤ upperFourLinear i
  exact_mod_cast hn.trans hc

theorem upper_four_radius_le {n k : ℕ} (hk : 1000 ≤ k) (hnX : n ≤ 4*k)
    {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2) :
    (upperFourRadius:ℝ) ≤ (k:ℝ)*sin θ := by
  have hkR : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (n:ℝ) ≤ 4*(k:ℝ) := by exact_mod_cast hnX
  have h := hU.trans (mul_le_mul_of_nonneg_right hnR (sq_nonneg _))
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ (k:ℝ) by positivity)
  norm_num [upperFourRadius]
  apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
  nlinarith only [hh,hkR]

theorem upper_four_scaled_linear_of_spec {n k N i : ℕ} {d : ℕ → ℝ}
    (hd : Spec k d) (hk : 1000 ≤ k) (hn : 0 < n) (hnX : n ≤ 4*k)
    {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2)
    (A : Finset ℤ) (a : ℤ) :
    (binLinear (A.erase a) (fun q => forgetDegree
      (literalMarkedPrimitive k N (cos θ) (sin θ) a q))).coeff i ≤
      ((upperFourRadius:ℝ)/((k:ℝ)*sin θ))*((upperFourLinear i:ℝ)/linearScale) := by
  obtain ⟨hb,ha,hfirst,hjump,hblock⟩ := primitive_checker_numerator_inputs hd (by omega)
  let c := fun v => linearShape 1000 v 4
  let V := fun v => (linearHead (c v):ℝ)/linearScale
  let T := fun v => 2*(linearHalfTail (c v):ℝ)/linearScale
  have shape (v : ℕ) : (linearShape 1000 v 4:ℝ) = checkerShape 1000 v (6/5) 4 := by
    simpa only [Nat.cast_ofNat] using cast_linearShape 1000 v 4
  refine literal_checker_scaled_linear_envelope (J:=31) (cap:=i) (G:=linearScale)
    (X:=(4:ℝ)) (by decide : 193 ≤ 1000) hk hn (by norm_num) (by exact_mod_cast hnX)
    hS (by norm_num) hU (by norm_num [upperFourRadius]) _
    hb ha hfirst hjump hblock upperFourLinear V T ?_ ?_ ?_ ?_ ?_ A a i le_rfl
  · intro v hv _
    exact checker_shape_tail_guard (by decide : 208 ≤ 1000) hv (by decide)
      (by norm_num) (by norm_num)
  · intro v _ _ t ht
    rw [← shape v]
    exact linearHead_upper _ t ht
  · intro v hv _
    rw [← shape v]
    rw [show 2*((31:ℕ):ℝ)+1=63 by norm_num]
    exact linearTail_upper (c v)
  · intro _ _ _
    dsimp only [V,T]
    have hG : (0:ℝ) ≤ linearScale := Nat.cast_nonneg _
    exact add_nonneg (div_nonneg (Nat.cast_nonneg _) hG)
      (div_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hG) (by norm_num))
  · intro v hv _
    exact linearTable_rounding 1000 4 upperFourRadius v hv (by norm_num [upperFourRadius])

theorem upper_four_linear_of_spec {n k N i : ℕ} {d : ℕ → ℝ}
    (hd : Spec k d) (hk : 1000 ≤ k) (hn : 0 < n) (hnX : n ≤ 4*k)
    {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2)
    (A : Finset ℤ) (a : ℤ) :
    (binLinear (A.erase a) (fun q => forgetDegree
      (literalMarkedPrimitive k N (cos θ) (sin θ) a q))).coeff i ≤
      (upperFourLinear i:ℝ)/linearScale :=
  (upper_four_scaled_linear_of_spec hd hk hn hnX hS hU A a).trans
    (mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity : 0 < (k:ℝ)*sin θ)).mpr (upper_four_radius_le hk hnX hS hU)))

#print axioms upper_four_recurrence
#print axioms upper_four_subtract_le
#print axioms upper_four_linear_of_spec
end OpenMathResearch.LongCycleExcedances
