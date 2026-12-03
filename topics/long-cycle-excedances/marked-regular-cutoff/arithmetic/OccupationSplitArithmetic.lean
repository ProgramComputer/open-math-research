import OccupationFastArithmetic

set_option autoImplicit false

namespace OpenMathResearch.LongCycleExcedances.OccupationCertificate

instance : Inhabited (Costs ℚ) := ⟨⟨0,0,0,0,0⟩⟩

def sameCosts (a b : Costs ℚ) : Prop :=
  a.principal=b.principal ∧ a.farValue=b.farValue ∧ a.regularJump=b.regularJump ∧
  a.markedCutoff=b.markedCutoff ∧ a.cutoffAtoms=b.cutoffAtoms

instance (a b : Costs ℚ) : Decidable (sameCosts a b) := by
  unfold sameCosts
  infer_instance

private theorem sameCosts_eq {a b : Costs ℚ} (h : sameCosts a b) : a=b := by
  cases a
  cases b
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

def statedCosts (s : Slab) (kernel : Array (Array ℕ)) (heads : Array (Costs ℚ)) : Costs ℚ :=
  centers.foldl (fun acc a => acc.add heads[a/2]!) (cachedTailCosts s kernel)

private theorem statedCosts_eq (s : Slab) (kernel q : Array (Array ℕ)) (heads : Array (Costs ℚ))
    (h : ∀ a ∈ centers, sameCosts (cachedHeadCosts s kernel a q[a/2]!) heads[a/2]!) :
    statedCosts s kernel heads = cachedCosts s kernel q := by
  unfold statedCosts cachedCosts
  suffices h' : ∀ (acc : Costs ℚ) (centers' : List ℕ),
      (∀ a ∈ centers', a ∈ centers) →
      centers'.foldl (fun acc a => acc.add heads[a/2]!) acc =
        centers'.foldl (fun acc a => acc.add (cachedHeadCosts s kernel a q[a/2]!)) acc from
    h' _ centers (fun _ ha => ha)
  intro acc centers' hmem
  induction centers' generalizing acc with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [sameCosts_eq (h a (hmem a List.mem_cons_self))]
    exact ih _ (fun v hv => hmem _ (List.mem_cons_of_mem _ hv))

def cachedLinearCheckAt (s : Slab) (kernel : Array (Array ℕ)) (a : ℕ) (l : Array ℕ) : Bool :=
  (List.range (s.last+1)).all fun b =>
    decide (cachedLinearWeight s kernel a b ≤ tickValue l[b]!)

def certificateOfSplitChecks (s : Slab) (kernel linear q : Array (Array ℕ))
    (heads : Array (Costs ℚ)) (caps : Costs ℕ) (margin : ℕ)
    (hpositive : 0 < margin) (geom : s.geometry)
    (hradial : radialTableCheck s kernel = true)
    (hlinear : ∀ a ∈ centers, cachedLinearCheckAt s kernel a linear[a/2]! = true)
    (hrec : ∀ a ∈ centers, recurrenceCheck s linear[a/2]! q[a/2]! = true)
    (hheads : ∀ a ∈ centers, sameCosts (cachedHeadCosts s kernel a q[a/2]!) heads[a/2]!)
    (hcost : (statedCosts s kernel heads).leTicks caps)
    (hmargin : (margin:ℚ)/10^6 ≤ s.baseline-tickValue caps.total) : SlabCertificate s :=
  certificateOfCachedChecks s kernel linear q caps margin hpositive geom hradial
    (List.all_eq_true.mpr hlinear) (List.all_eq_true.mpr hrec)
    (statedCosts_eq s kernel q heads hheads ▸ hcost) hmargin

#print axioms certificateOfSplitChecks
end OpenMathResearch.LongCycleExcedances.OccupationCertificate
