import ActiveSignBounds

set_option autoImplicit false

namespace OpenMathResearch.LongCycleExcedances.FiniteSigns

noncomputable def weightedTerms (y : ℝ) (offset : ℕ) (row : List ℕ) : List ℝ :=
  (row.zipIdx offset).map (fun ci => (ci.1:ℝ)*y^ci.2)

@[simp] theorem weightedTerms_length (y : ℝ) (offset : ℕ) (row : List ℕ) :
    (weightedTerms y offset row).length = row.length := by simp [weightedTerms]

theorem weightedTerms_append (y : ℝ) (offset : ℕ) (p q : List ℕ) :
    weightedTerms y offset (p++q) = weightedTerms y offset p ++ weightedTerms y (offset+p.length) q := by
  simp [weightedTerms,List.zipIdx_append]

theorem weightedTerms_get (y : ℝ) (offset : ℕ) (row : List ℕ) {i : ℕ} (hi : i < row.length) :
    (weightedTerms y offset row)[i]'(by simpa only [weightedTerms_length] using hi) =
      (coefficient row i:ℝ)*y^(offset+i) := by
  simp [weightedTerms,List.getElem_zipIdx,coefficient,List.getElem?_eq_getElem hi]

theorem weightedTerms_nonneg {y : ℝ} (hy : 0 ≤ y) (offset : ℕ) (row : List ℕ) :
    ∀ v ∈ weightedTerms y offset row, 0 ≤ v := by
  intro v hv
  obtain ⟨⟨c,i⟩,_,rfl⟩ := List.mem_map.mp hv
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy _)

noncomputable def evaluate (x : ℝ) : List ℕ → ℝ
  | [] => 0
  | c :: row => (c:ℝ)+x*evaluate x row

theorem weightedTerms_evaluate (y : ℝ) (offset : ℕ) (row : List ℕ) :
    alternatingSum (weightedTerms y offset row) = y^offset * evaluate (-y) row := by
  induction row generalizing offset with
  | nil => simp [weightedTerms,alternatingSum,evaluate]
  | cons c row ih =>
    change (c:ℝ)*y^offset-alternatingSum (weightedTerms y (offset+1) row) = _
    rw [ih,pow_succ,evaluate]
    ring

theorem isChain_of_adjacent_get {α : Type*} {r : α → α → Prop} (xs : List α)
    (h : ∀ i (hi : i+1 < xs.length), r (xs[i]'(by omega)) (xs[i+1]'hi)) : xs.IsChain r := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      apply List.isChain_cons_cons.mpr
      refine ⟨?_, ih ?_⟩
      · simpa using h 0 (by simp)
      · intro i hi
        have hi' : i+1+1 < (x :: y :: ys).length := by simpa only [List.length_cons,Nat.add_assoc] using Nat.succ_lt_succ hi
        simpa only [List.getElem_cons_succ,Nat.add_assoc] using h (i+1) hi'

private theorem logConcavityOK_sound (row : List ℕ) (h : logConcavityOK row = true)
    (i : ℕ) (hi : i+2 < row.length) :
    coefficient row i * coefficient row (i+2) ≤ (coefficient row (i+1))^2 := by
  induction row generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases rest with
    | nil => simp at hi
    | cons b rest =>
      cases rest with
      | nil => simp at hi
      | cons c rest =>
        rcases Bool.and_eq_true_iff.mp h with ⟨ha,hr⟩
        cases i with
        | zero => simpa [coefficient,pow_two] using (of_decide_eq_true ha : a*c≤b*b)
        | succ i =>
          have hi' : i+2 < (b :: c :: rest).length := by simpa only [List.length_cons,Nat.add_assoc] using Nat.lt_of_succ_lt_succ hi
          simpa only [coefficient,List.getElem?_cons_succ,Nat.add_assoc] using ih hr i hi'

/-- Checked coefficient log-concavity implies log-concavity of the actual
term magnitudes at every allowed positive modulus. -/
theorem weightedShape (row : List ℕ) (h : rowShapeOK row = true) {y : ℝ} (hy : 0 < y) :
    let f (i : ℕ) := (coefficient row i:ℝ)*y^i
    (∀ i < row.length, 0 < f i) ∧
      (∀ i, i+2 < row.length → f i*f (i+2) ≤ (f (i+1))^2) := by
  obtain ⟨hp,hc⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_,?_⟩
  · intro i hi
    have hpos : 0 < row[i] := of_decide_eq_true (List.all_eq_true.mp hp row[i] (List.getElem_mem hi))
    have hcoef : 0 < (coefficient row i:ℝ) := by
      rw [coefficient,List.getElem?_eq_getElem hi,Option.getD_some]
      exact_mod_cast hpos
    exact mul_pos hcoef (pow_pos hy _)
  · intro i hi
    change ((coefficient row i:ℝ)*y^i) * ((coefficient row (i+2):ℝ)*y^(i+2)) ≤ ((coefficient row (i+1):ℝ)*y^(i+1))^2
    have hl : (coefficient row i:ℝ)*coefficient row (i+2) ≤ (coefficient row (i+1):ℝ)^2 := by
      exact_mod_cast logConcavityOK_sound row hc i hi
    have hp : y^i*y^(i+2) = y^(2*(i+1)) := by rw [←pow_add]; congr 1; omega
    calc
      _ = ((coefficient row i:ℝ)*coefficient row (i+2))*(y^i*y^(i+2)) := by ring
      _ = ((coefficient row i:ℝ)*coefficient row (i+2))*y^(2*(i+1)) := by rw [hp]
      _ ≤ (coefficient row (i+1):ℝ)^2*y^(2*(i+1)) := mul_le_mul_of_nonneg_right hl (pow_nonneg hy.le _)
      _ = _ := by rw [two_mul,pow_add,pow_two]; ring

#print axioms weightedTerms_evaluate
#print axioms weightedShape
end OpenMathResearch.LongCycleExcedances.FiniteSigns
