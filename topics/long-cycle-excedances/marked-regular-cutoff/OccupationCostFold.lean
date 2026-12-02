import OccupationSlabWeights

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset OccupationCertificate

theorem occupation_fold_component {ι : Type*} (f : ι → Costs ℚ) (L : List ι) (pick : Costs ℚ → ℝ)
    (ha : ∀ A B, pick (A.add B)=pick A+pick B) (initial : Costs ℚ) :
    pick (L.foldl (fun acc i => acc.add (f i)) initial)=pick initial+(L.map (fun i => pick (f i))).sum := by
  induction L generalizing initial with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,ha,add_assoc]

theorem occupation_head_component (s : Slab) (a : ℕ) (q : Array ℕ) (pick : Costs ℚ → ℝ)
    (ha : ∀ A B, pick (A.add B)=pick A+pick B) :
    pick (headCosts s a q) =
      pick ⟨0,0,0,0,2*radialKernel s a 1*atomCost s (gap s a s.firstLength)⟩ +
        ∑ b ∈ range (s.last+1),pick (binCosts s a b q) := by
  unfold headCosts
  rw [occupation_fold_component _ _ pick ha]
  congr 1
  rw [←List.sum_toFinset _ (List.nodup_range ..),List.toFinset_range]

theorem occupation_total_component (s : Slab) (q : Array (Array ℕ)) (pick : Costs ℚ → ℝ)
    (ha : ∀ A B, pick (A.add B)=pick A+pick B) :
    pick (costs s q)=pick (tailCosts s)+
      (centers.map (fun a => pick (headCosts s a q[a/2]!))).sum :=
  occupation_fold_component _ _ pick ha _

theorem occupation_rounded_nonneg (s : Slab) (a : ℤ) (g : ℚ) : 0 ≤ radialKernel s a g :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem occupation_gap_nonneg (s : Slab) (a : ℕ) (g : ℚ) : 0 ≤ gap s a g := by
  have hn : 0 ≤ tail s := mul_nonneg (by norm_num [firstOmitted]) (occupation_rounded_nonneg ..)
  apply add_nonneg (div_nonneg hn (by norm_num))
  apply List.sum_nonneg
  intro v hv
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hv
  split
  · rfl
  · exact div_nonneg (occupation_rounded_nonneg ..) (Nat.cast_nonneg _)

theorem occupation_regular_weight_nonneg {g : ℚ} (hg : 0 < g) : 0 ≤ regularWeight g := by
  unfold regularWeight
  split <;> positivity

theorem occupation_bin_nonnegative (s : Slab) (ha : 0 < s.angle) (a b : ℕ) (q : Array ℕ) :
    let r := binCosts s a b q
    0 ≤ r.principal ∧ 0 ≤ r.farValue ∧ 0 ≤ r.regularJump ∧ 0 ≤ r.markedCutoff := by
  let mass := tickValue (2*q[b]!)
  let g := max 1 (s.lower-(b:ℚ)/4)
  let m := max 1 (s.lower-1-(b:ℚ)/4)
  have hm : 0 ≤ mass := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hg : 0 < g := zero_lt_one.trans_le (le_max_left ..)
  have hp : 0 ≤ max (probability s.minCutoff) (1/g) := (one_div_pos.mpr hg).le.trans (le_max_right ..)
  have hr := occupation_rounded_nonneg s (a:ℤ) (if b=0 then s.upper else g)
  have hw := occupation_regular_weight_nonneg hg
  have hv := occupation_regular_weight_nonneg (show 0 < m from zero_lt_one.trans_le (le_max_left ..))
  have hz := occupation_rounded_nonneg s (a:ℤ) 1
  have hj := occupation_gap_nonneg s a (m-1/(s.minCutoff:ℚ))
  dsimp only [binCosts]
  refine ⟨?_,?_,?_,?_⟩
  · split; exact mul_nonneg hm hp; rfl
  · split; exact mul_nonneg (mul_nonneg (mul_nonneg hm (Nat.cast_nonneg _)) hr) hp; rfl
  · exact div_nonneg (mul_nonneg (mul_nonneg hm hw) hr) ha.le
  · split; exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm hz) hv) hj) (sq_nonneg _); rfl

#print axioms occupation_head_component
#print axioms occupation_bin_nonnegative
end OpenMathResearch.LongCycleExcedances
