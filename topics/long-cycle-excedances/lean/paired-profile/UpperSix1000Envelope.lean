import CoarseLinearComparison
import CoarseProductSequential
import CoarseStarCertificate
import UpperSix1000LedgerData
import IntermediateRegularInputs

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace OpenMathResearch.LongCycleExcedances
open Finset Real CycleProbability
open scoped PowerSeries

def upperSix1000Radius : ℚ := 14

def upperSix1000Linear : ℕ → ℕ := literalLinearTable 1000 6 upperSix1000Radius

def upperSix1000Subtract (i : ℕ) : ℕ :=
  ⌊(coarseScale:ℚ)*rationalDegreeMass 1000 i*(3/4)/upperSix1000Radius⌋₊

private def upperSix1000CoarseLinear (i : ℕ) : ℕ :=
  ⌈(coarseScale:ℚ)*rationalDegreeMass 1000 i*(228/256)/upperSix1000Radius⌉₊

theorem upper_six_1000_linear_zero : upperSix1000Linear 0 = 0 := by decide

private theorem upper_six_1000_mass_nonneg {i : ℕ} (hi : 4 ≤ i) :
    0 ≤ rationalDegreeMass 1000 i := by
  by_cases ht : i≤8
  · interval_cases i <;> norm_num [rationalDegreeMass,rationalDegreeFloor]
  · simp only [rationalDegreeMass,if_neg (show ¬i<4 by omega),if_neg (show i≠4 by omega),if_neg ht]
    positivity

private theorem upper_six_1000_star_bound :
    linearHead (linearShape 1000 4 6)+linearHalfTail (linearShape 1000 4 6) ≤
      228*(linearScale/256) := by
  decide +kernel

private theorem upper_six_1000_shape_min {i : ℕ} (hi : 4 ≤ i) :
    0 < linearShape 1000 4 6 ∧ linearShape 1000 4 6 ≤ linearShape 1000 i 6 := by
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

private theorem upper_six_1000_linear_le_coarse (i : ℕ) :
    upperSix1000Linear i ≤ coarseLift*upperSix1000CoarseLinear i := by
  by_cases ht : i<4
  · simp [upperSix1000Linear,literalLinearTable,ht]
  have hi : 4 ≤ i := by omega
  let M := rationalDegreeMass 1000 i
  let c := linearShape 1000 i 6
  have hm : 0 ≤ M := upper_six_1000_mass_nonneg hi
  have hA : 0 < upperSix1000Radius := by norm_num [upperSix1000Radius]
  obtain ⟨hc,hcd⟩ := upper_six_1000_shape_min hi
  have hh := (Nat.add_le_add (linear_head_antitone hc.le hcd)
    (linear_half_tail_antitone hc hcd)).trans upper_six_1000_star_bound
  have hhead : ((linearHead c+linearHalfTail c:ℕ):ℚ) ≤ 228*((2:ℚ)^56/256) := by
    have hdv : ((linearScale/256:ℕ):ℚ)=(2:ℚ)^56/256 := by norm_num [linearScale]
    rw [←hdv]
    exact_mod_cast hh
  have hle : M*((linearHead c+linearHalfTail c:ℕ):ℚ)/upperSix1000Radius ≤
      (2:ℚ)^24*((coarseScale:ℚ)*M*(228/256)/upperSix1000Radius) := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhead hm) hA.le).trans_eq
    norm_num [coarseScale]
    ring
  unfold upperSix1000Linear
  rw [literalLinearTable,if_neg ht,Nat.ceil_le]
  change M*((linearHead c+linearHalfTail c:ℕ):ℚ)/upperSix1000Radius ≤ _
  apply hle.trans
  rw [Nat.cast_mul,coarseLift,Nat.cast_pow,Nat.cast_ofNat,upperSix1000CoarseLinear]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

private def upperSix1000LinearArray : Array ℕ :=
  ((List.range 241).map upperSix1000CoarseLinear).toArray

private theorem upper_six_1000_linear_array_get {i : ℕ} (hi : i < 241) :
    upperSix1000LinearArray[i]! = upperSix1000CoarseLinear i := by
  have hj : i < ((List.range 241).map upperSix1000CoarseLinear).length := by simpa using hi
  rw [upperSix1000LinearArray, List.getElem!_toArray]
  simp only [getElem!_pos, hj, List.getElem_map, List.getElem_range]

private theorem linear_ledger_1000 : upperSix1000L = upperSix1000LinearArray := by
  decide +kernel

private theorem cert_0 : checkSequentialBlock upperSix1000L upperSix1000Q 0 24 = true := by
  decide +kernel
private theorem cert_24 : checkSequentialBlock upperSix1000L upperSix1000Q 24 24 = true := by
  decide +kernel
private theorem cert_48 : checkSequentialBlock upperSix1000L upperSix1000Q 48 24 = true := by
  decide +kernel
private theorem cert_72 : checkSequentialBlock upperSix1000L upperSix1000Q 72 24 = true := by
  decide +kernel
private theorem cert_96 : checkSequentialBlock upperSix1000L upperSix1000Q 96 24 = true := by
  decide +kernel
private theorem cert_120 : checkSequentialBlock upperSix1000L upperSix1000Q 120 24 = true := by
  decide +kernel
private theorem cert_144 : checkSequentialBlock upperSix1000L upperSix1000Q 144 24 = true := by
  decide +kernel
private theorem cert_168 : checkSequentialBlock upperSix1000L upperSix1000Q 168 24 = true := by
  decide +kernel
private theorem cert_192 : checkSequentialBlock upperSix1000L upperSix1000Q 192 24 = true := by
  decide +kernel
private theorem cert_216 : checkSequentialBlock upperSix1000L upperSix1000Q 216 24 = true := by
  decide +kernel

theorem upper_six_1000_coarse_recurrence : ∀ m < 240,
    ∑ ij ∈ antidiagonal m,
      (ij.1+1)*upperSix1000CoarseLinear (ij.1+1)*upperSix1000Q[ij.2]! ≤
      (m+1)*upperSix1000Q[m+1]!*coarseScale := by
  intro m hm
  have hL : m+2 ≤ upperSix1000L.size := by change m+2 ≤ 241; omega
  have hQ : m+1 ≤ upperSix1000Q.size := by change m+1 ≤ 241; omega
  have hsum :
      (∑ ij ∈ antidiagonal m,
        (ij.1+1)*upperSix1000CoarseLinear (ij.1+1)*upperSix1000Q[ij.2]!) =
      ∑ ij ∈ antidiagonal m, (ij.1+1)*upperSix1000L[ij.1+1]!*upperSix1000Q[ij.2]! := by
    apply sum_congr rfl
    intro ij hij
    have e := mem_antidiagonal.mp hij
    rw [linear_ledger_1000, upper_six_1000_linear_array_get (by omega : ij.1+1 < 241)]
  rw [hsum]

  by_cases h0 : m < 24
  · exact recurrence_of_sequential_check cert_0 (by omega) (by omega) hL hQ
  by_cases h24 : m < 48
  · exact recurrence_of_sequential_check cert_24 (by omega) (by omega) hL hQ
  by_cases h48 : m < 72
  · exact recurrence_of_sequential_check cert_48 (by omega) (by omega) hL hQ
  by_cases h72 : m < 96
  · exact recurrence_of_sequential_check cert_72 (by omega) (by omega) hL hQ
  by_cases h96 : m < 120
  · exact recurrence_of_sequential_check cert_96 (by omega) (by omega) hL hQ
  by_cases h120 : m < 144
  · exact recurrence_of_sequential_check cert_120 (by omega) (by omega) hL hQ
  by_cases h144 : m < 168
  · exact recurrence_of_sequential_check cert_144 (by omega) (by omega) hL hQ
  by_cases h168 : m < 192
  · exact recurrence_of_sequential_check cert_168 (by omega) (by omega) hL hQ
  by_cases h192 : m < 216
  · exact recurrence_of_sequential_check cert_192 (by omega) (by omega) hL hQ
  exact recurrence_of_sequential_check cert_216 (by omega) (by omega) hL hQ

def upperSix1000Ledger (b : ℕ) : ℕ := coarseLift * upperSix1000Q[b]!

theorem upper_six_1000_ledger_zero : upperSix1000Ledger 0 = linearScale := by decide

theorem upper_six_1000_recurrence (m : ℕ) (hm : m < 240) :
    ∑ ij ∈ antidiagonal m,
      (ij.1+1)*upperSix1000Linear (ij.1+1)*upperSix1000Ledger ij.2 ≤
      (m+1)*upperSix1000Ledger (m+1)*linearScale := by
  refine le_trans ?_ (lift_coarse_recurrence (upper_six_1000_coarse_recurrence m hm))
  apply sum_le_sum
  intro ij _
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (upper_six_1000_linear_le_coarse _))

theorem upper_six_1000_subtract_le (i : ℕ) :
    coarseLift*upperSix1000Subtract i ≤ upperSix1000Linear i := by
  by_cases ht : i<4
  · simp [upperSix1000Linear,upperSix1000Subtract,literalLinearTable,rationalDegreeMass,ht]
  let m := rationalDegreeMass 1000 i
  let c := linearShape 1000 i 6
  have hm : 0 ≤ m := upper_six_1000_mass_nonneg (by omega)
  have hA : 0 < upperSix1000Radius := by norm_num [upperSix1000Radius]
  let x := (coarseScale:ℚ)*m*(3/4)/upperSix1000Radius
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hf : (upperSix1000Subtract i:ℚ) ≤ x := Nat.floor_le hx
  have hg : (2:ℚ)^24*coarseScale*(3/4) ≤ ((linearHead c+linearHalfTail c:ℕ):ℚ) := by
    rw [show (2:ℚ)^24*coarseScale*(3/4) = ((3*linearScale/4:ℕ):ℚ) by
      norm_num [coarseScale,linearScale]]
    exact_mod_cast (linear_head_lower_two_poles c).trans (Nat.le_add_right _ _)
  have hh : (2:ℚ)^24*x ≤ m*((linearHead c+linearHalfTail c:ℕ):ℚ)/upperSix1000Radius := by
    calc
      _ = m*((2:ℚ)^24*coarseScale*(3/4))/upperSix1000Radius := by dsimp only [x]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg hm) hA.le
  have hn := (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℚ)≤2^24)).trans hh
  have hc : m*((linearHead c+linearHalfTail c:ℕ):ℚ)/upperSix1000Radius ≤ (upperSix1000Linear i:ℚ) := by
    unfold upperSix1000Linear literalLinearTable
    rw [if_neg ht]
    exact Nat.le_ceil _
  change 2^24*upperSix1000Subtract i ≤ upperSix1000Linear i
  exact_mod_cast hn.trans hc

theorem upper_six_1000_radius_le {n k : ℕ} (hk : 1000 ≤ k) (hnX : n ≤ 6*k)
    {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2) :
    (upperSix1000Radius:ℝ) ≤ (k:ℝ)*sin θ := by
  have hkR : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (n:ℝ) ≤ 6*(k:ℝ) := by exact_mod_cast hnX
  have h := hU.trans (mul_le_mul_of_nonneg_right hnR (sq_nonneg _))
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ (k:ℝ) by positivity)
  norm_num [upperSix1000Radius]
  apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
  nlinarith only [hh,hkR]

theorem upper_six_1000_scaled_linear_of_spec {n k N i : ℕ} {d : ℕ → ℝ}
    (hd : Spec k d) (hk : 1000 ≤ k) (hn : 0 < n) (hnX : n ≤ 6*k)
    {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2)
    (A : Finset ℤ) (a : ℤ) :
    (binLinear (A.erase a) (fun q => forgetDegree
      (literalMarkedPrimitive k N (cos θ) (sin θ) a q))).coeff i ≤
      ((upperSix1000Radius:ℝ)/((k:ℝ)*sin θ))*((upperSix1000Linear i:ℝ)/linearScale) := by
  obtain ⟨hb,ha,hfirst,hjump,hblock⟩ := primitive_checker_numerator_inputs hd (by omega)
  let c := fun v => linearShape 1000 v 6
  let V := fun v => (linearHead (c v):ℝ)/linearScale
  let T := fun v => 2*(linearHalfTail (c v):ℝ)/linearScale
  have shape (v : ℕ) : (linearShape 1000 v 6:ℝ) = checkerShape 1000 v (6/5) 6 := by
    simpa only [Nat.cast_ofNat] using cast_linearShape 1000 v 6
  refine literal_checker_scaled_linear_envelope (J:=31) (cap:=i) (G:=linearScale)
    (X:=(6:ℝ)) (by decide : 193 ≤ 1000) hk hn (by norm_num) (by exact_mod_cast hnX)
    hS (by norm_num) hU (by norm_num [upperSix1000Radius]) _
    hb ha hfirst hjump hblock upperSix1000Linear V T ?_ ?_ ?_ ?_ ?_ A a i le_rfl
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
    exact linearTable_rounding 1000 6 upperSix1000Radius v hv (by norm_num [upperSix1000Radius])

theorem upper_six_1000_linear_of_spec {n k N i : ℕ} {d : ℕ → ℝ}
    (hd : Spec k d) (hk : 1000 ≤ k) (hn : 0 < n) (hnX : n ≤ 6*k)
    {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2)
    (A : Finset ℤ) (a : ℤ) :
    (binLinear (A.erase a) (fun q => forgetDegree
      (literalMarkedPrimitive k N (cos θ) (sin θ) a q))).coeff i ≤
      (upperSix1000Linear i:ℝ)/linearScale :=
  (upper_six_1000_scaled_linear_of_spec hd hk hn hnX hS hU A a).trans
    (mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity : 0 < (k:ℝ)*sin θ)).mpr (upper_six_1000_radius_le hk hnX hS hU)))

#print axioms upper_six_1000_recurrence
#print axioms upper_six_1000_subtract_le
#print axioms upper_six_1000_linear_of_spec
end OpenMathResearch.LongCycleExcedances
