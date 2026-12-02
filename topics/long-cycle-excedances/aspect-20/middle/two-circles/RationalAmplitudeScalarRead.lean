import RationalAmplitudeScalar
import RationalAmplitudeReaders
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances.RationalAmplitude
open Finset

def fixedValue (x : ℕ) : ℝ := (x:ℝ)/scale

theorem fixedValue_nonneg (x : ℕ) : 0 ≤ fixedValue x := by
  unfold fixedValue
  positivity

private theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]

private theorem factorsStep_upper {k previous : ℕ} {factors : List ℕ}
    (hk : 0 < k) (h : factorsStep k previous factors = true)
    {a : ℝ} (ha : a ≤ fixedValue previous) {j : ℕ} (hj : j < factors.length) :
    a*(1+3/(k:ℝ))^(j+1)+1 ≤ fixedValue (factors[j]?.getD 0) := by
  induction factors generalizing previous a j with
  | nil => simp at hj
  | cons f fs ih =>
    simp only [factorsStep,Bool.and_eq_true,decide_eq_true_eq] at h
    have hkR : (0:ℝ) < k := by exact_mod_cast hk
    have hb : 0 ≤ (1:ℝ)+3/k := by positivity
    have hstep : fixedValue previous * (1+3/(k:ℝ)) ≤ fixedValue (f-scale) := by
      have hc : (previous:ℝ)*(k+3) ≤ (k:ℝ)*((f-scale:ℕ):ℝ) := by
        exact_mod_cast h.1.2
      unfold fixedValue
      apply (le_div_iff₀ scale_pos).mpr
      have he : (previous:ℝ)/scale*(1+3/(k:ℝ))*scale = (previous:ℝ)*(k+3)/k := by
        field_simp [scale_pos.ne',hkR.ne']
      rw [he]
      exact (div_le_iff₀ hkR).mpr (by simpa only [mul_comm] using hc)
    have hnext := (mul_le_mul_of_nonneg_right ha hb).trans hstep
    cases j with
    | zero =>
      simp only [Nat.zero_add,pow_one,List.getElem?_cons_zero,Option.getD_some]
      apply (add_le_add_left hnext 1).trans_eq
      simp only [fixedValue,Nat.cast_sub h.1.1]
      field_simp [scale_pos.ne']
      ring
    | succ j =>
      have hshift : a * (1+3/(k:ℝ))^(j+1+1) =
          (a*(1+3/(k:ℝ)))*(1+3/(k:ℝ))^(j+1) := by
        rw [pow_succ']
        ring
      rw [hshift]
      simpa only [List.getElem?_cons_succ] using ih h.2 hnext (by simpa using hj)

/-- A kernel-validated weight list bounds the corresponding powers over every
cutoff in the group. -/
theorem factors_upper {first k : ℕ} {factors : List ℕ}
    (h : factorsValid first factors = true) (hk : first ≤ k)
    {j : ℕ} (hj : j < factors.length) :
    (1+3/(k:ℝ))^(j+1)+1 ≤ fixedValue (factors[j]?.getD 0) := by
  simp only [factorsValid,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh : (0:ℝ) < first := by exact_mod_cast h.1
  have hbase : (1:ℝ)+3/k ≤ 1+3/(first:ℝ) := by
    have hR : (first:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) hh hR) 1
  have ht := factorsStep_upper h.1 h.2 (a := 1) (by norm_num [fixedValue,scale]) hj
  rw [one_mul] at ht
  exact (add_le_add_left (pow_le_pow_left₀ (by positivity) hbase _) 1).trans ht

/-- A coefficientwise upper bound reads the finite, nonnegative dot product
in real units. Arrays can be longer than the actual cutoff's range. -/
theorem weightedSum_upper {costs factors : List ℕ} {m : ℕ}
    (hc : m ≤ costs.length) (hf : m ≤ factors.length) (u v : ℕ → ℝ)
    (hu : ∀ j < m, 0 ≤ u j ∧ u j ≤ fixedValue (costs[j]?.getD 0))
    (hv : ∀ j < m, 0 ≤ v j ∧ v j ≤ fixedValue (factors[j]?.getD 0)) :
    ∑ j ∈ range m, u j*v j ≤ (weightedSum costs factors:ℝ)/(scale:ℝ)^2 := by
  induction m generalizing costs factors u v with
  | zero => simpa using div_nonneg (Nat.cast_nonneg _) (sq_nonneg (scale:ℝ))
  | succ m ih =>
    cases costs with
    | nil => simp at hc
    | cons c costs =>
      cases factors with
      | nil => simp at hf
      | cons f factors =>
        have hc' : m ≤ costs.length := by simpa using hc
        have hf' : m ≤ factors.length := by simpa using hf
        have hu' j (hj : j < m) : 0 ≤ u (j+1) ∧ u (j+1) ≤ fixedValue (costs[j]?.getD 0) := by
          simpa using hu (j+1) (by omega)
        have hv' j (hj : j < m) : 0 ≤ v (j+1) ∧ v (j+1) ≤ fixedValue (factors[j]?.getD 0) := by
          simpa using hv (j+1) (by omega)
        have h₀ : u 0*v 0 ≤ fixedValue c*fixedValue f := by
          have huc : 0 ≤ u 0 ∧ u 0 ≤ fixedValue c := by simpa using hu 0 (by omega)
          have hvf : 0 ≤ v 0 ∧ v 0 ≤ fixedValue f := by simpa using hv 0 (by omega)
          exact mul_le_mul huc.2 hvf.2 hvf.1 (fixedValue_nonneg _)
        rw [sum_range_succ']
        apply (add_le_add (ih hc' hf' (fun j => u (j+1)) (fun j => v (j+1)) hu' hv') h₀).trans_eq
        simp only [weightedSum,Nat.cast_add,Nat.cast_mul,fixedValue,add_div]
        rw [add_comm]
        congr 1
        field_simp

/-- The local scalar check gives its prefactor bound and strict log budget at
the weighted sum itself. -/
theorem scalarBounds {box : ScalarBox} {costs factors : List ℕ}
    (h : box.accepts costs factors = true) :
    box.prefactorUpper ≤ expTaylorLower (1/8)^box.tick ∧
      box.logUpper (weightedSum costs factors) < -5 := by
  unfold ScalarBox.accepts at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.2, lt_of_le_of_lt ?_ h.2⟩
  have hr : (weightedSum costs factors:ℚ) ≤ (box.amplitudeCap:ℚ) := by
    exact_mod_cast h.1.1
  unfold ScalarBox.logUpper
  exact sub_le_sub_right
    (add_le_add_right (div_le_div_of_nonneg_right hr (sq_nonneg (scale:ℚ))) _) _

theorem ScalarBox.acceptsAt_of_legacy {box : ScalarBox} {costs factors : List ℕ}
    (h : box.accepts costs factors = true) :
    box.acceptsAt 1000 20 1 5 costs factors = true := by
  simp only [ScalarBox.acceptsAt,ScalarBox.accepts,ScalarBox.penaltyLowerAt,ScalarBox.penaltyLower,
    ScalarBox.logUpper,penalty,Nat.cast_one,div_one,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact h

theorem scalarBoundsAt {box : ScalarBox} {sizeFloor aspect prefactorDivisor : Nat}
    {margin : Rat} {costs factors : List Nat}
    (h : box.acceptsAt sizeFloor aspect prefactorDivisor margin costs factors = true) :
    box.prefactorUpper / prefactorDivisor ≤ expTaylorLower (1/8)^box.tick ∧
      (box.tick:Rat)/8+(weightedSum costs factors:Rat)/(scale^2)-
        box.penaltyLowerAt sizeFloor aspect < -margin := by
  unfold ScalarBox.acceptsAt at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.2, lt_of_le_of_lt ?_ h.2⟩
  have hr : (weightedSum costs factors:ℚ) ≤ (box.amplitudeCap:ℚ) := by
    exact_mod_cast h.1.1
  exact sub_le_sub_right
    (add_le_add_right (div_le_div_of_nonneg_right hr (sq_nonneg (scale:ℚ))) _) _

#print axioms factors_upper
#print axioms weightedSum_upper
#print axioms scalarBoundsAt
#print axioms scalarBounds
end OpenMathResearch.LongCycleExcedances.RationalAmplitude
