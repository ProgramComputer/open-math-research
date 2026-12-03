import ActiveSignSeries

set_option autoImplicit false

namespace OpenMathResearch.LongCycleExcedances.FiniteSigns

noncomputable def amplitude (row : List ℕ) (y : ℝ) (i : ℕ) : ℝ := (coefficient row i:ℝ)*y^i

private theorem take_term (row : List ℕ) {y : ℝ} {a i : ℕ} (ha : a ≤ row.length) (hi : i < a) :
    (weightedTerms y 0 (row.take a))[i]'(by simp [List.length_take, Nat.min_eq_left ha, hi]) = amplitude row y i := by
  have hi' : i < (row.take a).length := by simp [List.length_take,Nat.min_eq_left ha,hi]
  rw [weightedTerms_get y 0 (row.take a) hi',zero_add]
  simp only [amplitude,coefficient,List.getElem?_take_of_lt hi]

private theorem drop_term (row : List ℕ) {y : ℝ} {b i : ℕ} (hi : i < row.length-b) :
    (weightedTerms y b (row.drop b))[i]'(by simpa only [weightedTerms_length,List.length_drop] using hi) =
      amplitude row y (b+i) := by
  have hi' : i < (row.drop b).length := by simpa only [List.length_drop] using hi
  rw [weightedTerms_get y b (row.drop b) hi']
  simp only [amplitude,coefficient,List.getElem?_drop]

/-- The omitted low-degree part helps the requested sign when its last term
has favorable parity. One adjacent comparison checks the shoulder. -/
theorem low_degree_nonnegative (row : List ℕ) (hshape : rowShapeOK row = true) {y : ℝ} (hy : 0 < y)
    {first : ℕ} (hfirst : first ≤ row.length) (negative : Bool)
    (hstep : first < 2 ∨ amplitude row y (first-2) ≤ amplitude row y (first-1))
    (hpar : first=0 ∨ Bool.xor negative (odd (first-1))=false) :
    0 ≤ sign negative*alternatingSum (weightedTerms y 0 (row.take first)) := by
  let terms := weightedTerms y 0 (row.take first)
  by_cases hz : first=0
  · simp [hz,weightedTerms,alternatingSum]
  have hlen : terms.length=first := by simp [terms,List.length_take,Nat.min_eq_left hfirst]
  have hlenR : terms.reverse.length = first := by simp [hlen]
  obtain ⟨hpos,hlc⟩ := weightedShape row hshape hy
  change (∀ i < row.length, 0 < amplitude row y i) at hpos
  change (∀ i, i+2 < row.length → amplitude row y i * amplitude row y (i+2) ≤ (amplitude row y (i+1))^2) at hlc
  have hinc : terms.IsChain (fun x z => x ≤ z) := by
    apply isChain_of_adjacent_get
    intro i hi
    have hi' : i+1<first := by rwa [hlen] at hi
    have hf₂ : 2≤first := by omega
    have hboundary : amplitude row y (first-2) ≤ amplitude row y (first-2+1) := by
      simpa only [show first-2+1=first-1 by omega] using hstep.resolve_left (by omega)
    exact (take_term row (y:=y) hfirst (by omega : i < first)).le.trans
      ((rising_before (length:=row.length) (last:=first-2) (by omega) hpos hlc hboundary i (by omega)).trans
        (take_term row (y:=y) hfirst hi').symm.le)
  have hdec : terms.reverse.IsChain (fun x z => z ≤ x) := List.isChain_reverse.mpr hinc
  have hr : alternatingSum terms = (-1:ℝ)^(first-1)*alternatingSum terms.reverse := by
    simpa only [List.reverse_reverse,hlenR] using alternatingSum_reverse terms.reverse
  have hm := (alternatingSum_bounds terms.reverse
    (fun v hv => weightedTerms_nonneg hy.le 0 _ v (List.mem_reverse.mp hv)) hdec).1
  change 0 ≤ sign negative*alternatingSum terms
  rw [hr,←mul_assoc,←sign_odd,←sign_xor,hpar.resolve_left hz]
  simpa [sign] using hm

/-- The omitted high-degree part helps the requested sign when its first term
has favorable parity. One adjacent comparison checks the shoulder. -/
theorem high_degree_nonnegative (row : List ℕ) (hshape : rowShapeOK row = true) {y : ℝ} (hy : 0 < y)
    {stop : ℕ} (negative : Bool)
    (hstep : row.length ≤ stop+1 ∨ amplitude row y (stop+1) ≤ amplitude row y stop)
    (hpar : row.length ≤ stop ∨ Bool.xor negative (odd stop)=false) :
    0 ≤ sign negative*(-1:ℝ)^stop*alternatingSum (weightedTerms y stop (row.drop stop)) := by
  let terms := weightedTerms y stop (row.drop stop)
  by_cases hz : row.length ≤ stop
  · rw [List.drop_eq_nil_of_le hz]
    simp [weightedTerms,alternatingSum]
  have hlen : terms.length=row.length-stop := by simp [terms]
  obtain ⟨hpos,hlc⟩ := weightedShape row hshape hy
  change (∀ i < row.length, 0 < amplitude row y i) at hpos
  change (∀ i, i+2 < row.length → amplitude row y i * amplitude row y (i+2) ≤ (amplitude row y (i+1))^2) at hlc
  have hdec : terms.IsChain (fun x z => z ≤ x) := by
    apply isChain_of_adjacent_get
    intro i hi
    have hi' : i+1<row.length-stop := by rwa [hlen] at hi
    have hboundary := hstep.resolve_left (by omega)
    have hh := falling_after (length:=row.length) (first:=stop) hpos hlc hboundary (stop+i) (by omega) (by omega)
    have hi₀ : i<row.length-stop := by omega
    have hh' : amplitude row y (stop+(i+1)) ≤ amplitude row y (stop+i) := by simpa only [Nat.add_assoc] using hh
    exact (drop_term row hi').le.trans (hh'.trans (drop_term row (y:=y) hi₀).symm.le)
  have hm := (alternatingSum_bounds terms (weightedTerms_nonneg hy.le stop _) hdec).1
  change 0 ≤ sign negative*(-1:ℝ)^stop*alternatingSum terms
  rw [←sign_odd,←sign_xor,hpar.resolve_left hz]
  simpa [sign] using hm

#print axioms low_degree_nonnegative
#print axioms high_degree_nonnegative
end OpenMathResearch.LongCycleExcedances.FiniteSigns
