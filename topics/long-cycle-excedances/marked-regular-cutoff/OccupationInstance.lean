import OccupationSlabTable
import OccupationSlabWeights
import OccupationAtomCost
import OccupationUniform

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability OccupationCertificate

/-- Physical hypotheses for applying one checked rational slab to the
actual lower row and angle. The positive floors are derived from its certificate. -/
structure OccupationInstance (s : Slab) (k n : ℕ) (θ : ℝ) where
  geometry : s.geometry
  cutoff : s.minCutoff ≤ k
  lower : (s.lower:ℝ)*k ≤ n
  upper : (n:ℝ) ≤ (s.upper:ℝ)*k
  sine : 0 < sin θ
  load : (s.load:ℝ) ≤ (n:ℝ)*sin θ^2
  angle : (s.angle:ℝ) ≤ (k:ℝ)*sin θ

variable {s : Slab} {k n : ℕ} {θ : ℝ}

theorem OccupationInstance.constants (h : OccupationInstance s k n θ) :
    13 ≤ s.minCutoff ∧ 3 ≤ s.exponent ∧ 2*s.exponent+1 ≤ s.minCutoff ∧
    0 < (s.upper:ℝ) ∧ 0 < (s.load:ℝ) ∧ 0 < (s.angle:ℝ) ∧ 2*k ≤ n := by
  obtain ⟨hl,hx,hmin,_,heK,hvalid,hload,_,_,_⟩ := h.geometry
  have hkR : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hl' : (2:ℝ) ≤ s.lower := by exact_mod_cast hl.le
  refine ⟨hmin,occupation_slab_exponent s hmin,heK,?_,?_,?_,?_⟩
  · exact_mod_cast (show (0:ℚ) < s.upper by linarith)
  · exact_mod_cast (show (0:ℚ) < s.load by linarith)
  · exact_mod_cast hvalid.1
  · exact_mod_cast (mul_le_mul_of_nonneg_right hl' hkR).trans h.lower

theorem OccupationInstance.atom_budget (h : OccupationInstance s k n θ) (a : ℤ) (P : Finset ℤ)
    (J : ℚ) (hJ : 0 ≤ J)
    (hstar : (∑ q ∈ P, occupationKernel s.exponent s.load s.upper (1-1/(s.minCutoff:ℝ))
      (primitiveOddNumber q)/|primitiveOddNumber q-primitiveOddNumber a|) ≤ (J:ℝ)) :
    let f := occupiedPrimitive k (cos θ) (sin θ) a
    (1/sin θ)*‖PowerSeries.coeff (n+1-k) (∏ q ∈ P, cutoffAtomFactor k (f q))‖ ≤ (atomCost s J:ℝ) := by
  obtain ⟨hK,he,heK,hx,hu,hA,hn⟩ := h.constants
  have hk := h.cutoff
  have hmass := occupation_atom_mass he (by omega : 2 ≤ s.minCutoff) heK hk hx hu.le h.sine h.load h.upper a P hstar
  apply occupation_all_atoms (by omega : 0 < k) h.sine hx hu hA h.angle h.load h.upper (by exact_mod_cast hJ)
    (by exact_mod_cast occupation_atom_cost_nonneg s J) (by omega) a P hmass
  intro j heq
  obtain ⟨hlo,hhi⟩ := occupation_atom_count (by omega : 0 < k) (by omega : k ≤ n+1) heq
    (lo:=s.lower) (hi:=s.upper) (by exact_mod_cast h.lower) (by exact_mod_cast h.upper)
  exact_mod_cast (show atomWeight s J j ≤ atomCost s J from occupation_atom_cost_at s J hlo hhi)

theorem OccupationInstance.outer_radial (h : OccupationInstance s k n θ) (a : ℤ) :
    ‖primitiveAngularPole a θ‖^k ≤ occupationKernel s.exponent s.load s.upper 1 (primitiveOddNumber a) := by
  obtain ⟨_,he,heK,hx,hu,_,_⟩ := h.constants
  have hk := h.cutoff
  exact occupation_kernel_of_ratio (by omega : 0 < s.exponent) (by omega) hx hu.le zero_le_one
    h.sine h.load h.upper (by simp) a

theorem OccupationInstance.uniform_star (h : OccupationInstance s k n θ) (a : ℤ) (T : Finset ℤ) (ha : a ∉ T) :
    (∑ q ∈ T, occupationKernel s.exponent s.load s.upper (1-1/(s.minCutoff:ℝ)) (primitiveOddNumber q) /
      |primitiveOddNumber q-primitiveOddNumber a|) ≤ (uniformGap s:ℝ) := by
  obtain ⟨hK,he,_,hx,hu,_,_⟩ := h.constants
  exact (occupation_uniform_star he (by omega : 1 ≤ s.minCutoff) hu.le hx (occupation_slab_tail_guard s h.geometry)
    a T ha).trans (occupation_uniform_le_rounded s)

theorem OccupationInstance.uniform_product (h : OccupationInstance s k n θ) (P : Finset ℤ) (a : ℤ) (N : ℕ) :
    (Polynomial.eval 1 (forgetDegree (markedAbsoluteProduct (P.erase a) k N (occupiedPrimitive k (cos θ) (sin θ) a)))) ≤
      (uniformProduct s:ℝ) := by
  obtain ⟨hK,he,heK,hx,hu,hA,_⟩ := h.constants
  have hk := h.cutoff
  have hJ : (0:ℝ) ≤ uniformGap s := (by simpa using h.uniform_star a ∅ (notMem_empty a))
  have hr (q : ℤ) (_ : q ∈ P.erase a) : angularPoleRatio θ q^(k-1) ≤ occupationKernel s.exponent s.load
      s.upper (1-1/(s.minCutoff:ℝ)) (primitiveOddNumber q) :=
    occupation_mark_radial (by omega : 0 < s.exponent) heK hk hx hu.le h.sine h.load h.upper
      (le_refl 1) (s:=k) (by simp) q
  have hmax := h.geometry.2.2.2.2.2.2.2.2.2
  have hh : (11/4:ℝ)*(uniformGap s:ℝ)/(s.angle:ℝ) < 16 := by
    have hq : (11/4:ℚ)*uniformGap s/s.angle < 16 := hmax
    simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr hq
  have hh' := occupation_uniform_product (by omega : 2 ≤ k) h.sine hA h.angle hJ hh P a N _ hr
    (h.uniform_star a (P.erase a) (notMem_erase a P))
  simpa only [uniformProduct,totalMass,Rat.cast_inv,Rat.cast_pow,Rat.cast_sub,Rat.cast_div,
    Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one] using hh'

#print axioms OccupationInstance.atom_budget
#print axioms OccupationInstance.uniform_product
end OpenMathResearch.LongCycleExcedances
