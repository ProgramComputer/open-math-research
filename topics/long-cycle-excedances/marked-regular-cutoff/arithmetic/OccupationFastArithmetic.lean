import OccupationCertificate

set_option autoImplicit false

namespace OpenMathResearch.LongCycleExcedances.OccupationCertificate

/-- All radial lengths read by one slab. Reify the kernel once per column
and positive pole modulus, then share it across the distinguished centers. -/
inductive RadialColumn
  | first | unit | peak
  | linear (b : ℕ) | residual (b : ℕ) | forced (b : ℕ)

def RadialColumn.index : RadialColumn → ℕ
  | .first => 0
  | .unit => 1
  | .peak => 2
  | .linear b => 3+3*b
  | .residual b => 4+3*b
  | .forced b => 5+3*b

def RadialColumn.length (s : Slab) : RadialColumn → ℚ
  | .first => s.firstLength
  | .unit => 1
  | .peak => s.upper
  | .linear b => max 1 (((b-1:ℕ):ℚ)/4)-1/(s.minCutoff:ℚ)
  | .residual b => max 1 (s.lower-(b:ℚ)/4)
  | .forced b => max 1 (s.lower-1-(b:ℚ)/4)-1/(s.minCutoff:ℚ)

def radialColumns (s : Slab) : List RadialColumn :=
  [.first,.unit,.peak] ++ (List.range (s.last+1)).flatMap fun b => [.linear b,.residual b,.forced b]

private theorem first_mem (s : Slab) : RadialColumn.first ∈ radialColumns s := by
  simp [radialColumns]

private theorem unit_mem (s : Slab) : RadialColumn.unit ∈ radialColumns s := by
  simp [radialColumns]

private theorem peak_mem (s : Slab) : RadialColumn.peak ∈ radialColumns s := by
  simp [radialColumns]

private theorem iterated_mem (s : Slab) {b : ℕ} (hb : b ≤ s.last) {c : RadialColumn}
    (hc : c ∈ [RadialColumn.linear b,.residual b,.forced b]) : c ∈ radialColumns s := by
  apply List.mem_append.mpr
  exact Or.inr (List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),hc⟩)

def cachedRadial (table : Array (Array ℕ)) (p : ℤ) (c : RadialColumn) : ℚ :=
  tickValue ((table[c.index]!)[p.natAbs/2]!)

def radialTableCheck (s : Slab) (table : Array (Array ℕ)) : Bool :=
  (radialColumns s).all fun col =>
    (List.range 17).all fun j =>
      decide (cachedRadial table (2*(j:ℤ)+1) col = radialKernel s (2*(j:ℤ)+1) (col.length s))

private theorem radial_abs (s : Slab) (p : ℤ) (g : ℚ) :
    radialKernel s p g = radialKernel s (p.natAbs:ℤ) g := by
  have h : (p:ℚ)^2 = (p.natAbs:ℚ)^2 := by
    cases p with
    | ofNat n => simp
    | negSucc n => simp only [Int.cast_negSucc,Int.natAbs,Nat.cast_succ]; ring
  rw [radialKernel,radialKernel,rawKernel,rawKernel,Int.cast_natCast,h]

private theorem cachedRadial_eq {s : Slab} {table : Array (Array ℕ)}
    (h : radialTableCheck s table = true) {c : RadialColumn} (hc : c ∈ radialColumns s)
    {p : ℤ} (hp : p.natAbs ≤ 33 ∧ p.natAbs%2=1) :
    cachedRadial table p c = radialKernel s p (c.length s) := by
  let j := p.natAbs/2
  have hj : j < 17 := by omega
  have hz : p.natAbs = 2*j+1 := by omega
  have hm : (p.natAbs:ℤ) = 2*(j:ℤ)+1 := by exact_mod_cast hz
  have hcol := List.all_eq_true.mp h c hc
  have hread := of_decide_eq_true (List.all_eq_true.mp hcol j (List.mem_range.mpr hj))
  rw [←hm] at hread
  rw [radial_abs s p]
  simpa only [cachedRadial,Int.natAbs_natCast] using hread

private theorem retained_index {p : ℤ} (hp : p ∈ retained) :
    p.natAbs ≤ 33 ∧ p.natAbs%2=1 := by
  have h : retained.all (fun p => decide (p.natAbs ≤ 33 ∧ p.natAbs%2=1)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

private theorem center_index {a : ℕ} (ha : a ∈ centers) :
    (a:ℤ).natAbs ≤ 33 ∧ (a:ℤ).natAbs%2=1 := by
  have h : centers.all (fun a => decide ((a:ℤ).natAbs ≤ 33 ∧ (a:ℤ).natAbs%2=1)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h a ha)

def cachedTail (table : Array (Array ℕ)) : ℚ := 2*(firstOmitted:ℚ)^3*cachedRadial table firstOmitted .first

def cachedUniformGap (table : Array (Array ℕ)) : ℚ :=
  ((retained.map (cachedRadial table · .first)).sum+cachedTail table)/2

def cachedGap (table : Array (Array ℕ)) (a : ℕ) (c : RadialColumn) : ℚ :=
  cachedTail table/2 + (retained.map fun p =>
    if p = (a:ℤ) then 0 else cachedRadial table p c / ((p-(a:ℤ)).natAbs:ℚ)).sum

private theorem cachedTail_eq {s : Slab} {table : Array (Array ℕ)}
    (h : radialTableCheck s table = true) : cachedTail table = tail s := by
  rw [cachedTail,tail,cachedRadial_eq h (first_mem s) (by decide +kernel)]
  rfl

private theorem cachedUniformGap_eq {s : Slab} {table : Array (Array ℕ)}
    (h : radialTableCheck s table = true) : cachedUniformGap table = uniformGap s := by
  have hm : retained.map (cachedRadial table · .first) =
      retained.map (radialKernel s · s.firstLength) := by
    apply List.map_congr_left
    intro p hp
    exact cachedRadial_eq h (first_mem s) (retained_index hp)
  rw [cachedUniformGap,uniformGap,cachedTail_eq h,hm]

private theorem cachedGap_eq {s : Slab} {table : Array (Array ℕ)}
    (h : radialTableCheck s table = true) {c : RadialColumn} (hc : c ∈ radialColumns s)
    (a : ℕ) : cachedGap table a c = gap s a (c.length s) := by
  let f (p : ℤ) := if p = (a:ℤ) then 0 else cachedRadial table p c / ((p-(a:ℤ)).natAbs:ℚ)
  let g (p : ℤ) :=
    if p = (a:ℤ) then 0 else radialKernel s p (c.length s) / ((p-(a:ℤ)).natAbs:ℚ)
  have hm : retained.map f = retained.map g := by
    apply List.map_congr_left
    intro p hp
    dsimp only [f,g]
    rw [cachedRadial_eq h hc (retained_index hp)]
  unfold cachedGap gap
  rw [cachedTail_eq h]
  change _/2+(retained.map f).sum = _/2+(retained.map g).sum
  rw [hm]

def cachedLinearWeight (s : Slab) (table : Array (Array ℕ)) (a b : ℕ) : ℚ :=
  if b < 4 then 0 else degreeMass s.minCutoff b*cachedGap table a (.linear b)/s.angle

def cachedLinearTableCheck (s : Slab) (table linear : Array (Array ℕ)) : Bool :=
  centers.all fun a => (List.range (s.last+1)).all fun b =>
    decide (cachedLinearWeight s table a b ≤ tickValue ((linear[a/2]!)[b]!))

private theorem linear_from_cache {s : Slab} {table linear : Array (Array ℕ)}
    (h : radialTableCheck s table = true) (hc : cachedLinearTableCheck s table linear = true) :
    linearTableCheck s linear = true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  have hb' : b ≤ s.last := by have := List.mem_range.mp hb; omega
  have hm := cachedGap_eq h (iterated_mem s hb' (by simp : RadialColumn.linear b ∈ _)) a
  have hnum := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hc a ha) b hb)
  apply decide_eq_true
  simpa only [cachedLinearWeight,linearWeight,hm,RadialColumn.length] using hnum

def cachedBinCosts (s : Slab) (table : Array (Array ℕ)) (a b : ℕ) (q : Array ℕ) : Costs ℚ :=
  let mass := tickValue (2*q[b]!)
  let residual := max 1 (s.lower-(b:ℚ)/4)
  let prob := max (probability s.minCutoff) (1/residual)
  let radial := cachedRadial table a (if b=0 then .peak else .residual b)
  let forced := max 1 (s.lower-1-(b:ℚ)/4)
  ⟨if a=1 ∧ b≠0 then mass*prob else 0,
    if 1<a then mass*a*radial*prob else 0,
    mass*regularWeight residual*radial/s.angle,
    if b≤s.lastMarked then mass*cachedRadial table a .unit*regularWeight forced*
      cachedGap table a (.forced b)/s.angle^2 else 0,
    0⟩

private theorem cachedBinCosts_eq {s : Slab} {table : Array (Array ℕ)}
    (h : radialTableCheck s table = true) {a b : ℕ} (ha : a ∈ centers) (hb : b ≤ s.last)
    (q : Array ℕ) : cachedBinCosts s table a b q = binCosts s a b q := by
  have hp : cachedRadial table a (if b=0 then .peak else .residual b) =
      radialKernel s a (if b=0 then s.upper else max 1 (s.lower-(b:ℚ)/4)) := by
    by_cases h₀ : b=0
    · simpa only [if_pos h₀,RadialColumn.length] using
        cachedRadial_eq h (peak_mem s) (center_index ha)
    · simpa only [if_neg h₀,RadialColumn.length] using
        cachedRadial_eq h (iterated_mem s hb (by simp : RadialColumn.residual b ∈ _)) (center_index ha)
  rw [cachedBinCosts,binCosts,hp,cachedRadial_eq h (unit_mem s) (center_index ha),
    cachedGap_eq h (iterated_mem s hb (by simp : RadialColumn.forced b ∈ _))]
  rfl

def cachedHeadCosts (s : Slab) (table : Array (Array ℕ)) (a : ℕ) (q : Array ℕ) : Costs ℚ :=
  (List.range (s.last+1)).foldl (fun acc b => acc.add (cachedBinCosts s table a b q))
    ⟨0,0,0,0,2*cachedRadial table a .unit*atomCost s (cachedGap table a .first)⟩

def cachedTailCosts (s : Slab) (table : Array (Array ℕ)) : Costs ℚ :=
  let g := cachedUniformGap table
  let v := cachedTail table*((1-(11/4)*g/s.angle/16)^16)⁻¹
  ⟨0,v,v/s.angle,v*g/s.angle^2,cachedTail table*atomCost s g⟩

def cachedCosts (s : Slab) (table q : Array (Array ℕ)) : Costs ℚ :=
  centers.foldl (fun acc a => acc.add (cachedHeadCosts s table a q[a/2]!)) (cachedTailCosts s table)

private theorem fold_eq_on {α β : Type} (l : List α) (f g : β → α → β)
    (h : ∀ x ∈ l, ∀ b, f b x = g b x) (b : β) :
    l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x List.mem_cons_self]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

private theorem cachedHeadCosts_eq {s : Slab} {table : Array (Array ℕ)}
    (h : radialTableCheck s table = true) {a : ℕ} (ha : a ∈ centers) (q : Array ℕ) :
    cachedHeadCosts s table a q = headCosts s a q := by
  rw [cachedHeadCosts,headCosts,cachedRadial_eq h (unit_mem s) (center_index ha),
    cachedGap_eq h (first_mem s)]
  apply fold_eq_on
  intro b hb acc
  rw [cachedBinCosts_eq h ha (by have := List.mem_range.mp hb; omega)]

private theorem cachedTailCosts_eq {s : Slab} {table : Array (Array ℕ)}
    (h : radialTableCheck s table = true) : cachedTailCosts s table = tailCosts s := by
  rw [cachedTailCosts,tailCosts,cachedUniformGap_eq h,cachedTail_eq h]
  rfl

theorem cachedCosts_eq {s : Slab} {table : Array (Array ℕ)} (h : radialTableCheck s table = true)
    (q : Array (Array ℕ)) : cachedCosts s table q = costs s q := by
  rw [cachedCosts,costs,cachedTailCosts_eq h]
  apply fold_eq_on
  intro a ha acc
  rw [cachedHeadCosts_eq h ha]

/-- Check exactly the original certificate with shared, authenticated radial
reads. The cached evaluator can contribute no optimistic rounding. -/
def certificateOfCachedChecks (s : Slab) (table linear q : Array (Array ℕ))
    (caps : Costs ℕ) (margin : ℕ)
    (hpositive : 0 < margin) (geom : s.geometry)
    (hradial : radialTableCheck s table = true)
    (hlinear : cachedLinearTableCheck s table linear = true)
    (hrec : recurrenceTableCheck s linear q = true)
    (hcost : (cachedCosts s table q).leTicks caps)
    (hmargin : (margin:ℚ)/10^6 ≤ s.baseline-tickValue caps.total) : SlabCertificate s :=
  certificateOfChecks s linear q caps margin hpositive geom (linear_from_cache hradial hlinear)
    hrec (cachedCosts_eq hradial q ▸ hcost) hmargin

#print axioms cachedCosts_eq
#print axioms certificateOfCachedChecks
end OpenMathResearch.LongCycleExcedances.OccupationCertificate
