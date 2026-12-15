import OccupationSignedMarkedComparison
import PrimitiveCheckerMass

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Polynomial Real CycleProbability

private theorem principal_singleton_majorant {k s : ℕ} (hk : 2 ≤ k) (hs : k ≤ s)
    {θ : ℝ} (hS : 0 < sin θ) {q : ℤ} (hq : q≠0) (cap : ℝ) :
    principalSingletonAllowance k s θ q cap =
      ((k:ℝ)*|originalNumeratorCoeff k s|) *
        (‖(pairedPoleDenom (cos θ) (sin θ) q)⁻¹‖^(s-1) /
          (2 * |(q:ℝ)| * ((k:ℝ)*sin θ))) * (if s < 2*k then cap else 1) := by
  have hkR : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hqR : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  unfold principalSingletonAllowance
  by_cases h : s < 2*k
  · rw [if_pos h,if_pos ⟨hs,h⟩]
    field_simp [hS.ne',hkR.ne',abs_ne_zero.mpr hqR]
  · have hgap :
        ‖pairedPoleDenom (cos θ) (sin θ) q-pairedPoleDenom (cos θ) (sin θ) 0‖ =
          2 * |(q:ℝ)| * sin θ := by
      rw [pairedPoleDenom_sub]
      simp only [Int.cast_zero,sub_zero,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS]
      norm_num
    rw [if_neg h,if_neg (fun hh => h hh.2),
      literalPrimitive_norm_formula (by omega) hs _ hS.ne',norm_mul,norm_div,norm_pow,hgap,
      coeff_cutoffCycleNumerator_eq_original hk,Complex.norm_real,Real.norm_eq_abs,mul_one]
    field_simp [hS.ne',hkR.ne',abs_ne_zero.mpr hqR]

/-- The signed bin uses the sine cap for the atom at the cutoff and for the
ordinary first block. The positive coefficient at twice the cutoff retains
its full allowance. The radial bound includes the principal pole gap. -/
theorem principal_singleton_first_bin_bound {K k N i : ℕ}
    (hK : 2 ≤ K) (hKk : K ≤ k) (hi4 : 4 ≤ i) (hi8 : i ≤ 8)
    {θ : ℝ} (hS : 0 < sin θ) {q : ℤ} (hq : q ≠ 0) (cap : ℕ → ℝ) {c R : ℝ}
    (hc : 0 ≤ c) (hR : 0 ≤ R)
    (hcap : ∀ s ∈ primitiveDegrees k N i, s < 2*k → 0 ≤ cap s ∧ cap s ≤ c)
    (hrad : ∀ s ∈ primitiveDegrees k N i,
      ‖(pairedPoleDenom (cos θ) (sin θ) q)⁻¹‖^(s-1) /
        (2 * |(q:ℝ)| * ((k:ℝ)*sin θ)) ≤ R) :
    (forgetDegree (markDegreeBin k N
      (fun s => principalSingletonAllowance k s θ q (cap s)))).coeff i ≤
        checkerDegreeMass K i*R -
          (checkerDegreeMass K i-(if i=8 then 1/(4*(K:ℝ)) else 0))*R*(1-c) := by
  let T := primitiveDegrees k N i
  let J : ℝ := if i=8 then 1/(4*(K:ℝ)) else 0
  let a (s : ℕ) := |originalNumeratorCoeff k s|
  let A (s : ℕ) := principalSingletonAllowance k s θ q (cap s)
  have hk : 2 ≤ k := hK.trans hKk
  have hk0 : 0 < k := by omega
  have hi0 : 0 < i := by omega
  have hkR : (0:ℝ)<k := by exact_mod_cast hk0
  have hJ : 0 ≤ J := by unfold J; split <;> positivity
  have hupper (s : ℕ) (hs : s ∈ T) : s ≤ 2*k := by
    have he := (degreeBin_iff hk0 hi0).mp (mem_filter.mp hs).2
    have hm := Nat.mul_le_mul_right k hi8
    omega
  have hbin2 (hh : 2*k ∈ T) : i=8 := by
    have he := (degreeBin_iff hk0 hi0).mp (mem_filter.mp hh).2
    by_contra hne
    have hm := Nat.mul_le_mul_right k (by omega : i ≤ 7)
    omega
  have hregular : (k:ℝ)*(∑ s ∈ T.erase (2*k), a s) ≤ checkerDegreeMass K i-J := by
    by_cases he : i=4
    · have hmem : 2*k ∉ T := fun hh => by have := hbin2 hh; omega
      rw [erase_eq_of_notMem hmem]
      have hprim := primitive_all_checker_bin_mass (N:=N) (i:=i) hK hKk
        (originalNumeratorCoeff k) (originalNumeratorCoeff_at_cutoff hk)
        (fun _ => originalNumeratorCoeff_between hk)
        (by
          have hh := originalNumeratorCoeff_at_twice_pos_lt hk
          exact (abs_of_pos hh.1).trans_le hh.2.le)
        (fun _ _ => originalNumeratorCoeff_factorial_block hk)
      simpa [a,T,J,he] using hprim
    · exact primitive_regular_checker_bin_mass hK hKk (by omega) hi8 (originalNumeratorCoeff k)
        (fun _ => originalNumeratorCoeff_between hk)
  have hpoint (s : ℕ) (hs : s ∈ T.erase (2*k)) : A s ≤ ((k:ℝ)*a s)*R*c := by
    have ht := (mem_erase.mp hs).2
    have hks : k ≤ s := (mem_Icc.mp (mem_filter.mp ht).1).1
    have hlt : s < 2*k := lt_of_le_of_ne (hupper s ht) (mem_erase.mp hs).1
    dsimp only [A]
    rw [principal_singleton_majorant hk hks hS hq,if_pos hlt]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (hrad s ht) (by positivity)
    · exact (hcap s ht hlt).2
    · exact (hcap s ht hlt).1
    · positivity
  have hsum : (∑ s ∈ T.erase (2*k), A s) ≤ (checkerDegreeMass K i-J)*R*c := by
    apply (sum_le_sum (fun s hs => hpoint s hs)).trans
    simp only [←sum_mul,←mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hregular hR) hc
  have htotal : (∑ s ∈ T, A s) ≤ (checkerDegreeMass K i-J)*R*c+J*R := by
    by_cases hmem : 2*k ∈ T
    · rw [←sum_erase_add T A hmem]
      apply add_le_add hsum
      have hj := originalNumeratorCoeff_at_twice_pos_lt hk
      have hb : (k:ℝ)*a (2*k) ≤ J := by
        simp only [J,if_pos (hbin2 hmem),a,abs_of_pos hj.1]
        calc
          _ ≤ (k:ℝ)*(1/(4*(k:ℝ)^2)) := mul_le_mul_of_nonneg_left hj.2.le hkR.le
          _ = 1/(4*(k:ℝ)) := by field_simp
          _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by
            have h := (show (K:ℝ) ≤ k by exact_mod_cast hKk)
            linarith)
      dsimp only [A]
      rw [principal_singleton_majorant hk (by omega) hS hq,if_neg (by omega),mul_one]
      exact mul_le_mul hb (hrad _ hmem) (by positivity) hJ
    · rw [erase_eq_of_notMem hmem] at hsum
      exact hsum.trans (le_add_of_nonneg_right (mul_nonneg hJ hR))
  rw [coeff_forgetDegree_markDegreeBin]
  change (∑ s ∈ Icc k N, if degreeBin k s=i then A s else 0) ≤ _
  rw [←sum_filter]
  change (∑ s ∈ T, A s) ≤ _
  apply htotal.trans_eq
  unfold J
  ring

/-- Round the unsigned linear coefficient once, then subtract the saving
from the unsigned coefficient before rounding. -/
theorem principal_signed_bin_calibrated {K k N i : ℕ}
    (hK : 2 ≤ K) (hKk : K ≤ k) (hi4 : 4 ≤ i) (hi8 : i ≤ 8)
    {θ : ℝ} (hS : 0 < sin θ) (T : Finset ℤ) (hT : (0:ℤ) ∉ T)
    (radial cap : ℤ → ℝ) (rounding : ℝ)
    (hc : ∀ q ∈ T, 0 ≤ cap q) (hR : ∀ q ∈ T, 0 ≤ radial q)
    (hrad : ∀ q ∈ T, ∀ s ∈ primitiveDegrees k N i,
      ‖(pairedPoleDenom (cos θ) (sin θ) q)⁻¹‖^(s-1) /
        (2 * |(q:ℝ)| * ((k:ℝ)*sin θ)) ≤ radial q)
    (hround : ∑ q ∈ T, checkerDegreeMass K i*radial q ≤ rounding) :
    (forgetDegree (∑ q ∈ T, markDegreeBin k N
      (fun s => principalSingletonAllowance k s θ q (cap q)))).coeff i ≤
      rounding - (checkerDegreeMass K i-(if i=8 then 1/(4*(K:ℝ)) else 0))*
        (∑ q ∈ T, radial q*(1-cap q)) := by
  have hsum :=
    sum_le_sum (fun q hq => principal_singleton_first_bin_bound hK hKk hi4 hi8 hS
      (fun hz => hT (hz ▸ hq)) (fun _ => cap q) (hc q hq) (hR q hq)
      (fun _ _ _ => ⟨hc q hq,le_rfl⟩) (hrad q hq))
  simp only [forgetDegree,Polynomial.map_sum,finsetSum_coeff]
  simp only [sum_sub_distrib,mul_assoc,←mul_sum] at hsum
  simp only [←mul_sum] at hround
  exact hsum.trans (sub_le_sub_right hround _)

#print axioms principal_singleton_first_bin_bound
#print axioms principal_signed_bin_calibrated
end OpenMathResearch.LongCycleExcedances
