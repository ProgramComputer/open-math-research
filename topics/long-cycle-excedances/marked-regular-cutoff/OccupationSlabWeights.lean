import OccupationSlabSum
import OccupationRow

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability OccupationCertificate

theorem occupation_nat_floor_cast (q : ℚ) : (⌊q⌋ : ℤ).toNat=⌊(q:ℝ)⌋₊ := by
  rw [←Int.floor_toNat,Rat.floor_cast]

theorem occupation_last_cast (s : Slab) : s.last=⌊5*((s.upper:ℝ)-1+1/(s.minCutoff:ℝ))⌋₊ := by
  unfold Slab.last
  rw [occupation_nat_floor_cast]
  push_cast
  rfl

theorem occupation_last_marked_cast (s : Slab) : s.lastMarked=⌊5*((s.upper:ℝ)-2+1/(s.minCutoff:ℝ))⌋₊ := by
  unfold Slab.lastMarked
  rw [occupation_nat_floor_cast]
  push_cast
  rfl

theorem occupation_regular_weight_cast (g : ℚ) : (regularWeight g:ℝ)=occupationRegWeight g := by
  by_cases h : 2 ≤ g
  · have h' : (2:ℝ) ≤ g := by exact_mod_cast h
    rw [regularWeight,if_pos h,occupationRegWeight,if_pos h',occupation_nat_floor_cast]
    push_cast
    rfl
  · have h' : ¬ (2:ℝ) ≤ g := by exact_mod_cast h
    rw [regularWeight,if_neg h,occupationRegWeight,if_neg h']
    push_cast
    rfl

theorem occupation_prob_cast (K : ℕ) : (probability K:ℝ)=occupationProb K := by
  by_cases high : 100 ≤ K
  · norm_num [probability,occupationProb,high]
  · by_cases middle : 22 ≤ K <;> norm_num [probability,occupationProb,high,middle]

theorem occupation_rounded_length (s : Slab) (b : ℕ) :
    ((max 1 (s.lower-(b:ℚ)/4):ℚ):ℝ)=occupationLength s.lower b := by
  simp [occupationLength]

private theorem le_fold_max (f : ℕ → ℚ) (L : List ℕ) (x : ℚ) :
    x ≤ L.foldl (fun acc j => max acc (f j)) x ∧
      ∀ j ∈ L, f j ≤ L.foldl (fun acc j => max acc (f j)) x := by
  induction L generalizing x with
  | nil => simp
  | cons i L ih =>
    obtain ⟨hx,hr⟩ := ih (max x (f i))
    refine ⟨(le_max_left ..).trans hx,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact (le_max_right ..).trans hx
    · exact hr j h

theorem occupation_atom_cost_nonneg (s : Slab) (g : ℚ) : 0 ≤ atomCost s g :=
  (le_fold_max _ _ _).1

theorem occupation_atom_cost_at (s : Slab) (g : ℚ) {h : ℕ}
    (hl : ⌊s.lower⌋₊ ≤ h) (hu : h ≤ ⌊s.upper⌋₊) :
    atomWeight s g h ≤ atomCost s g := by
  let lo := ⌊s.lower⌋₊
  let hi := ⌊s.upper⌋₊
  have hj : h-lo ∈ List.range (hi+1-lo) := List.mem_range.mpr (by dsimp only [lo,hi]; omega)
  have hsum := (le_fold_max (fun j => atomWeight s g (lo+j)) (List.range (hi+1-lo)) 0).2 (h-lo) hj
  rw [show lo+(h-lo)=h by dsimp only [lo]; omega] at hsum
  simpa only [atomCost,Int.floor_toNat,lo,hi] using hsum

#print axioms occupation_atom_cost_at
#print axioms occupation_regular_weight_cast
end OpenMathResearch.LongCycleExcedances
