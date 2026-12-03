import OccupationOmittedRow
import OccupationInstance
import OccupationCutoffLoss
import OccupationUniformMark

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability OccupationCertificate

def occupationOuterWeight (s : Slab) (a : ℤ) : ℝ :=
  |primitiveOddNumber a| * occupationKernel s.exponent s.load s.upper (1-1/(s.minCutoff:ℝ)) (primitiveOddNumber a)

theorem occupation_tail_round (s : Slab) :
    2*33^3*occupationKernel s.exponent s.load s.upper (1-1/(s.minCutoff:ℝ)) 33 ≤ (tail s:ℝ) := by
  have hr : (rawKernel s 33 s.firstLength : ℝ) ≤ (radialKernel s 33 s.firstLength : ℝ) :=
    by exact_mod_cast radial_le_kernel s 33 s.firstLength
  rw [occupation_raw_cast] at hr
  unfold tail firstOmitted
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa [Slab.firstLength] using hr

theorem OccupationInstance.omitted_weight {s : Slab} {k n : ℕ} {θ : ℝ} (h : OccupationInstance s k n θ)
    (S : Finset ℤ) (hS : ∀ q ∈ S, q ∉ signedHead 15) :
    (∑ q ∈ S,occupationOuterWeight s q) ≤ (tail s:ℝ) := by
  obtain ⟨hK,he,_,hx,hu,_,_⟩ := h.constants
  have hKinv : 1/(s.minCutoff:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast (show 0 < s.minCutoff by omega))).mpr
    (by exact_mod_cast (show 1 ≤ s.minCutoff by omega))
  exact (occupation_physical_tail he hu.le hx (sub_nonneg.mpr hKinv) (occupation_slab_tail_guard s h.geometry)
    S hS).trans (occupation_tail_round s)

/-- Uniform contributions per unit of omitted signed-pole weight. These
are the four entries in the arithmetic tail budget. -/
theorem OccupationInstance.omitted_costs {s : Slab} {k n : ℕ} {θ : ℝ}
    (h : OccupationInstance s k n θ) (P : Finset ℤ) (a : ℤ) :
    let Z := occupationOuterWeight s a
    let E : ℝ := uniformProduct s
    let J : ℝ := uniformGap s
    occupationOldCost k n θ P a ≤ Z*E ∧
      occupationJumpCost k n θ P a ≤ Z*(E/s.angle) ∧
      occupationInsertion k n θ a (P.erase a) ≤
        Z*(J*E/s.angle^2+(atomCost s (uniformGap s):ℝ)) := by
  let W (g : ℝ) := occupationKernel s.exponent s.load s.upper g (primitiveOddNumber a)
  let Z := occupationOuterWeight s a
  let E : ℝ := uniformProduct s
  let J : ℝ := uniformGap s
  obtain ⟨hK,he,heK,hx,hu,hA,_⟩ := h.constants
  have hk := h.cutoff
  have hKpos : (0:ℝ) < s.minCutoff := by exact_mod_cast (show 0 < s.minCutoff by omega)
  have hKinv : 1/(s.minCutoff:ℝ) ≤ 1 := (div_le_one hKpos).mpr (by exact_mod_cast (show 1 ≤ s.minCutoff by omega))
  have hcomp : W 1 ≤ W (1-1/(s.minCutoff:ℝ)) := occupation_kernel_decreasing hu.le hx
    (sub_nonneg.mpr hKinv) (sub_le_self 1 (one_div_pos.mpr hKpos).le) a
  have hp := primitive_odd_abs_ge_one a
  have hW : 0 ≤ W (1-1/(s.minCutoff:ℝ)) := occupation_kernel_nonnegative hu.le hx (sub_nonneg.mpr hKinv) a
  have hz : W 1 ≤ Z := hcomp.trans (le_mul_of_one_le_left hW hp)
  have hJq : (0:ℚ) ≤ uniformGap s := by simpa using h.uniform_star a ∅ (notMem_empty a)
  have hE : 0 ≤ E := by
    change 0 ≤ (uniformProduct s:ℝ)
    exact_mod_cast (show 0 ≤ uniformProduct s from inv_nonneg.mpr (Even.pow_nonneg (by decide) _))
  have hR := occupation_omitted_row (by omega : 13 ≤ k) (by omega : 0 < s.exponent) (by omega)
    hu.le hx h.sine h.load h.upper hA h.angle P a (h.uniform_product P a (n+1))
  have hU := h.uniform_star a (P.erase a) (notMem_erase a P)
  have hm := occupation_uniform_mark (N:=n+1-k) he (by omega : 2 ≤ s.minCutoff) heK hk hx hu.le h.sine
    h.load h.upper hA h.angle hE (P.erase a) a (fun q _ => by
      have heq : (P.erase a).erase q=(P.erase q).erase a := by
        ext x
        simp only [mem_erase]
        tauto
      rw [heq]
      exact h.uniform_product (P.erase q) a (n+1-k)) hU
  have hat := h.atom_budget a (P.erase a) (uniformGap s) hJq hU
  have hi := occupation_insertion_cap (by omega : 2 ≤ k) h.sine a (P.erase a)
    ((h.outer_radial a).trans hz) hm hat
  refine ⟨hR.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomp (abs_nonneg _)) hE),?_,hi⟩
  exact hR.2.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hz hA.le) hE).trans_eq (by ring))

#print axioms OccupationInstance.omitted_costs
end OpenMathResearch.LongCycleExcedances
