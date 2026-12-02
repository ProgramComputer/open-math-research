import HighAnglePoleLattice
import HighAngleOccupiedMass
import HighAngleScalarCaps

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open CycleProbability Finset Polynomial Real

theorem high_angle_ratio_le_one {θ : ℝ} (hS : 0 < sin θ) (q : ℤ) : angularPoleRatio θ q ≤ 1 := by
  have h := principal_pole_ratio_norm_le (cos θ) hS.ne' q
  rwa [div_eq_mul_inv,norm_mul,principal_angular_unit,one_mul] at h

theorem high_angle_principal_ratio_one (θ : ℝ) (q : ℤ) (hq : q = 0 ∨ q = -1) : angularPoleRatio θ q = 1 := by
  have hpos : 0 ≤ angularPoleRatio θ q := norm_nonneg _
  have hp : (2*(q:ℝ)+1)^2 = 1 := by rcases hq with rfl | rfl <;> norm_num
  have hs := angular_pole_ratio_squared θ q
  rw [hp,sub_self,zero_mul,add_zero,inv_one] at hs
  nlinarith only [hs,hpos]

def highAnglePrincipalPoles : Finset ℤ := {0,-1}

theorem high_angle_split_poles (A : Finset ℤ) (f : ℤ → ℝ) :
    ∑ q ∈ A, f q = (∑ q ∈ A ∩ highAnglePrincipalPoles, f q) + ∑ q ∈ (A.erase 0).erase (-1), f q := by
  have hd : Disjoint (A ∩ highAnglePrincipalPoles) ((A.erase 0).erase (-1)) := by
    rw [disjoint_left]
    intro q hp hf
    have hp' : q = 0 ∨ q = -1 := by simpa [highAnglePrincipalPoles] using (mem_inter.mp hp).2
    have hf' := mem_erase.mp hf
    rcases hp' with rfl | rfl
    · exact (mem_erase.mp hf'.2).1 rfl
    · exact hf'.1 rfl
  have hA : A ∩ highAnglePrincipalPoles ∪ (A.erase 0).erase (-1) = A := by
    ext q
    simp only [highAnglePrincipalPoles,mem_union,mem_inter,mem_insert,mem_singleton,mem_erase]
    tauto
  rw [←sum_union hd,hA]

theorem high_angle_principal_card (A : Finset ℤ) : (A ∩ highAnglePrincipalPoles).card ≤ 2 := by
  exact (card_le_card inter_subset_right).trans (by decide)

private theorem principal_card_erase (A : Finset ℤ) {a : ℤ} (ha : a = 0 ∨ a = -1) :
    (A.erase a ∩ highAnglePrincipalPoles).card ≤ 1 := by
  apply (card_le_card (t:=highAnglePrincipalPoles.erase a) ?_).trans
  · rcases ha with rfl | rfl <;> decide
  · intro q hq
    exact mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hq).1).1,(mem_inter.mp hq).2⟩

private theorem power_sum (A : Finset ℤ) {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ)
    {p : ℕ} (hp : 12 ≤ p) :
    ∑ q ∈ A, angularPoleRatio θ q ^ p ≤ ((A ∩ highAnglePrincipalPoles).card:ℝ) + 1/45 := by
  have hS' : 0 < sin θ := by linarith
  rw [high_angle_split_poles]
  apply add_le_add
  · have h := sum_le_sum (s:=A ∩ highAnglePrincipalPoles) (fun q _ =>
      pow_le_one₀ (norm_nonneg _) (high_angle_ratio_le_one hS' q) : ∀ q ∈ A ∩ highAnglePrincipalPoles, angularPoleRatio θ q^p ≤ 1)
    simpa only [sum_const,nsmul_eq_mul,mul_one] using h
  · apply (sum_le_sum (g:=fun q => angularPoleRatio θ q ^ 12) ?_).trans
    · apply high_angle_far_twelfth hS _ <;> simp
    · exact fun q _ => pow_le_pow_of_le_one (norm_nonneg _) (high_angle_ratio_le_one hS' q) hp

/-- At degree at least the cutoff, the total pole weight is bounded by the
contribution of the two unit poles and the strict far-pole bound. -/
theorem high_angle_power_sum {k : ℕ} (hk : 13 ≤ k) {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ)
    (A : Finset ℤ) : ∑ q ∈ A, angularPoleRatio θ q ^ k ≤ 2 + 1/60 := by
  have hS' : 0 < sin θ := by linarith
  rw [high_angle_split_poles]
  apply add_le_add
  · have hc : ((A ∩ highAnglePrincipalPoles).card:ℝ) ≤ 2 := by exact_mod_cast high_angle_principal_card A
    apply le_trans _ hc
    have h := sum_le_sum (s:=A ∩ highAnglePrincipalPoles) (fun q _ =>
      pow_le_one₀ (norm_nonneg _) (high_angle_ratio_le_one hS' q) : ∀ q ∈ A ∩ highAnglePrincipalPoles, angularPoleRatio θ q^k ≤ 1)
    simpa only [sum_const,nsmul_eq_mul,mul_one] using h
  · apply high_angle_far_power hk hS _ <;> simp

private theorem odd_gap_ge_two {q a : ℤ} (hq : q ≠ a) : 2 ≤ |primitiveOddNumber q-primitiveOddNumber a| := by
  have h : (1:ℝ) ≤ |((q-a:ℤ):ℝ)| := by
    have hp : 0 < |q-a| := abs_pos.mpr (sub_ne_zero.mpr hq)
    have h' : 1 ≤ |q-a| := by omega
    exact_mod_cast h'
  have he : primitiveOddNumber q-primitiveOddNumber a = 2*((q-a:ℤ):ℝ) := by
    unfold primitiveOddNumber
    push_cast
    ring
  rw [he,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  linarith

private theorem star_bound {k : ℕ} (hk : 13 ≤ k) {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ)
    (A : Finset ℤ) (a : ℤ) :
    ∑ q ∈ A.erase a, highAngleStarKernel k θ a q ≤ (((A.erase a ∩ highAnglePrincipalPoles).card:ℝ) + 1/45)/10 := by
  have hkr : (13:ℝ) ≤ k := by exact_mod_cast hk
  have hload : 5 ≤ (k:ℝ)*sin θ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hkr) (show 0 ≤ sin θ by linarith),hS]
  have hpt (q : ℤ) (hq : q ∈ A.erase a) :
      highAngleStarKernel k θ a q ≤ angularPoleRatio θ q ^ (k-1)/10 := by
    unfold highAngleStarKernel
    apply div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _) (by norm_num)
    nlinarith only [odd_gap_ge_two (ne_of_mem_erase hq),hload,
      mul_nonneg (sub_nonneg.mpr (odd_gap_ge_two (ne_of_mem_erase hq))) (show 0 ≤ (k:ℝ)*sin θ by linarith)]
  exact (sum_le_sum hpt).trans (by
    rw [←sum_div]
    exact div_le_div_of_nonneg_right (power_sum (A.erase a) hS (show 12 ≤ k-1 by omega)) (by norm_num))

/-- Norm majorants for the entire true pole product, both at one and tilted.
The principal bound uses the fact that the distinguished pole is erased. -/
theorem high_angle_literal_product_caps {k : ℕ} {d : ℕ → ℝ} (hd : Spec k d)
    (hk : 13 ≤ k) {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) (A : Finset ℤ) (a : ℤ) (N : ℕ) :
    let P := forgetDegree (markedAbsoluteProduct (A.erase a) k N (occupiedPrimitive k (cos θ) (sin θ) a))
    ((a=0 ∨ a= -1) → P.eval 1 ≤ 4/3) ∧ P.eval 1 ≤ 9/5 ∧ P.eval (9/8) ≤ 28 := by
  dsimp only
  have hS' : 0 < sin θ := by linarith
  have hk' : 0 < k := by omega
  have hfull : ∑ q ∈ A.erase a, highAngleStarKernel k θ a q ≤ 91/450 := by
    have hcard : ((A.erase a ∩ highAnglePrincipalPoles).card:ℝ) ≤ 2 := by exact_mod_cast high_angle_principal_card (A.erase a)
    linarith only [star_bound hk hS A a,hcard]
  have hm : ∑ s ∈ Icc k N, ((k:ℝ)*|numeratorDiff k d s|)*(1:ℝ)^degreeBin k s ≤ 11/4 := by
    simpa using (high_angle_numerator_mass hd (show 2 ≤ k by omega) N).le
  refine ⟨?_,?_,?_⟩
  · intro ha
    have hnear : ∑ q ∈ A.erase a, highAngleStarKernel k θ a q ≤ 23/225 := by
      have hcard : ((A.erase a ∩ highAnglePrincipalPoles).card:ℝ) ≤ 1 := by exact_mod_cast principal_card_erase A ha
      linarith only [star_bound hk hS A a,hcard]
    exact (high_angle_marked_product_bound hd hk' hS' A a N (by norm_num) hnear hm).trans
      (by rw [show (23/225:ℝ)*(11/4)=253/900 by norm_num]; exact high_angle_near_product_cap)
  · exact (high_angle_marked_product_bound hd hk' hS' A a N (by norm_num) hfull hm).trans
      (by rw [show (91/450:ℝ)*(11/4)=1001/1800 by norm_num]; exact high_angle_all_product_cap)
  · exact (high_angle_marked_product_bound hd hk' hS' A a N (by norm_num) hfull
      (tilted_numerator_mass hd (show 2 ≤ k by omega) N).le).trans
      (by rw [show (91/450:ℝ)*16=728/225 by norm_num]; exact high_angle_tilted_product_cap)

#print axioms high_angle_power_sum
#print axioms high_angle_literal_product_caps
end OpenMathResearch.LongCycleExcedances
