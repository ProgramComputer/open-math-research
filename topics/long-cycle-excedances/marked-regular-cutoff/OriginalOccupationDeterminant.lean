import OccupationSumJoin

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real Finset OpenMathResearch.LongCycleExcedances CycleProbability OccupationCertificate

private theorem principal_cost_in_total (s : Slab) (c : SlabCertificate s) (ha : 0 < s.angle) :
    ((headCosts s 1 c.q[0]!).principal:ℝ) ≤ ((costs s c.q).principal:ℝ) := by
  rw [occupation_total_component _ _ (fun x => (x.principal:ℝ)) (fun _ _ => Rat.cast_add ..)]
  simp only [tailCosts,Rat.cast_zero,zero_add]
  let f (p : ℕ) : ℝ := (headCosts s p c.q[p/2]!).principal
  have hd : centers.Nodup := by decide
  have hmem : (1:ℕ) ∈ centers.toFinset := by decide
  have hb := single_le_sum (f:=f) (s:=centers.toFinset) (fun p _ => (occupation_head_pos ha p _).1) hmem
  rw [List.sum_toFinset f hd] at hb
  exact hb

/-- A certified occupation slab proves strict positivity for the sine
determinant of the two original unweighted permutation enumerators. -/
theorem original_occupation_determinant {s : Slab} {k n : ℕ} {θ : ℝ} (h : OccupationInstance s k n θ)
    (c : SlabCertificate s) (hC : 0 ≤ cos θ) : 0 < scaledOriginalDeterminant k n θ := by
  obtain ⟨hK,_,_,_,_,hA,hsize⟩ := h.constants
  have hk := h.cutoff
  have hAq : 0 < s.angle := by exact_mod_cast hA
  let D := costs s c.q
  let E : ℝ := uniformProduct s
  let J : ℝ := uniformGap s
  let atom : ℝ := atomCost s (uniformGap s)
  have hJq : (0:ℚ) ≤ uniformGap s := by simpa using h.uniform_star 0 ∅ (notMem_empty 0)
  have hJ : 0 ≤ J := (Rat.cast_nonneg (K:=ℝ)).mpr hJq
  have hE : 0 ≤ E := (Rat.cast_nonneg (K:=ℝ)).mpr (show 0 ≤ uniformProduct s from inv_nonneg.mpr (Even.pow_nonneg (by decide) _))
  have hAtom : 0 ≤ atom := (Rat.cast_nonneg (K:=ℝ)).mpr (occupation_atom_cost_nonneg s (uniformGap s))
  let total : ℝ := (D.principal:ℝ)+D.farValue+D.regularJump+D.markedCutoff+D.cutoffAtoms
  have hnum : total < (s.baseline:ℝ) := by
    simpa only [total,D,Rat.cast_add] using (Rat.cast_lt (K:=ℝ)).mpr c.numeric_positive
  have hmargin := hnum.trans (occupation_slab_baseline s (by omega : 2≤k) (by omega : k≤n) h.lower)
  apply occupation_determinant_positive (by omega) h.sine hC (sub_pos.mpr hmargin)
  intro M
  let P := symmetricPoleWindow M
  have hprincipal := (occupation_center_principal h c P).trans (principal_cost_in_total s c hAq)
  have hfar := occupation_join_component h c ((P.erase 0).erase (-1)) (occupationOldCost k n θ P)
    (fun x => (x.farValue:ℝ)) (fun _ _ => Rat.cast_add ..)
    (fun p _ => (occupation_head_pos hAq p _).2.1) (fun a ha hH => by
      have hp : 1 < (occupationPole a).natAbs := by
        have h₀ := (mem_erase.mp (mem_erase.mp ha).2).1
        have h₁ := (mem_erase.mp ha).1
        unfold occupationPole
        omega
      exact (occupation_center_rows h c P a hH).1 hp)
    E hE (fun a _ _ => (h.omitted_costs P a).1) (by
      simp only [tailCosts,Rat.cast_mul,E])
  have hregular := occupation_join_component h c P (occupationJumpCost k n θ P)
    (fun x => (x.regularJump:ℝ)) (fun _ _ => Rat.cast_add ..)
    (fun p _ => (occupation_head_pos hAq p _).2.2.1)
    (fun a _ hH => (occupation_center_rows h c P a hH).2)
    (E/(s.angle:ℝ)) (div_nonneg hE hA.le) (fun a _ _ => (h.omitted_costs P a).2.1) (by
      dsimp only [tailCosts,E]
      push_cast
      ring)
  have hins := occupation_join_component h c P (fun a => occupationInsertion k n θ a (P.erase a))
    (fun x => (x.markedCutoff:ℝ)+(x.cutoffAtoms:ℝ)) (fun _ _ => by
      dsimp only [Costs.add]
      push_cast
      ring)
    (fun p _ => (occupation_head_pos hAq p _).2.2.2)
    (fun a _ hH => occupation_center_insertion h c P a hH)
    (J*E/(s.angle:ℝ)^2+atom) (add_nonneg (div_nonneg (mul_nonneg hJ hE) (sq_nonneg _)) hAtom)
    (fun a _ _ => (h.omitted_costs P a).2.2) (by
      dsimp only [tailCosts,J,E,atom]
      push_cast
      ring)
  exact occupation_window_determinant (by omega : 2 ≤ k) (by omega) h.sine hprincipal hfar hregular hins

#print axioms original_occupation_determinant
end RepositoryQuotientAudit
