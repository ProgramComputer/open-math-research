import DeficiencyJets

namespace LadderMark

private def lineAt (l : List Jet) (k : ℕ) : Jet := l[k]?.getD 0

private def addLines : List Jet → List Jet → List Jet
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y)::addLines xs ys

private theorem lineAt_addLines (xs ys : List Jet) (k : ℕ) :
    lineAt (addLines xs ys) k = lineAt xs k + lineAt ys k := by
  induction xs generalizing ys k with
  | nil => simp [addLines, lineAt]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addLines, lineAt]
    | cons y ys =>
      cases k with
      | zero => simp [addLines, lineAt]
      | succ k => simpa [addLines, lineAt] using ih ys k

private def sumLines : List (List Jet) → List Jet
  | [] => []
  | x::xs => addLines x (sumLines xs)

private theorem lineAt_sumLines {ι : Type*} (l : List ι) (f : ι → List Jet)
    (k : ℕ) :
    lineAt (sumLines (l.map f)) k = (l.map fun i => lineAt (f i) k).sum := by
  induction l with
  | nil => simp [sumLines, lineAt]
  | cons i l ih => simp [sumLines, lineAt_addLines, ih]

private def shiftLine : ℕ → List Jet → List Jet
  | 0, l => l
  | d+1, l => 0 :: shiftLine d l

private theorem lineAt_shiftLine (l : List Jet) (d k : ℕ) :
    lineAt (shiftLine d l) k = if d ≤ k then lineAt l (k-d) else 0 := by
  induction d generalizing k with
  | zero => simp [shiftLine]
  | succ d ih =>
    cases k with
    | zero => simp [shiftLine, lineAt]
    | succ k => simpa [shiftLine, lineAt] using ih k

private def takePad : ℕ → List Jet → List Jet
  | 0, _ => []
  | n+1, [] => 0 :: takePad n []
  | n+1, x::xs => x :: takePad n xs

private theorem length_takePad (n : ℕ) (l : List Jet) : (takePad n l).length = n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => cases l <;> simp [takePad, ih]

private theorem lineAt_takePad (l : List Jet) (n k : ℕ) (h : k < n) :
    lineAt (takePad n l) k = lineAt l k := by
  induction n generalizing l k with
  | zero => omega
  | succ n ih =>
    cases l with
    | nil =>
      cases k with
      | zero => simp [takePad, lineAt]
      | succ k => simpa [takePad, lineAt] using ih [] k (by omega)
    | cons x xs =>
      cases k with
      | zero => simp [takePad, lineAt]
      | succ k => simpa [takePad, lineAt] using ih xs k (by omega)

private theorem jmonomial_zero (a b : ℤ) (m : ℕ) : jmonomial a b m 0 = 0 := by
  cases m with
  | zero => simp [jmonomial, jscale]
  | succ m => cases m <;> simp [jmonomial, jscale, jmulX]

private theorem lineAt_monomial_map (a b : ℤ) (l : List Jet) (m k : ℕ) :
    lineAt (l.map (jmonomial a b m)) k = jmonomial a b m (lineAt l k) := by
  simp only [lineAt, List.getElem?_map]
  cases l[k]? <;> simp [jmonomial_zero]

/-- Apply the sparse transfer coefficients to whole shifted lists.
List-wise addition avoids indexing the source row afresh at each degree. -/
def advanceDJFast (a b : ℤ) (K : ℕ) (u : JetTable) : JetTable :=
  stages.map fun dst => takePad (K+1) (sumLines (stages.map fun src =>
    sumLines ((stepWeights src dst).map fun w =>
      shiftLine (3-w.1) ((u[src.idx]?.getD []).map (jmonomial a b w.2)))))

theorem advanceDJFast_eq (a b : ℤ) (K : ℕ) (u : JetTable) :
    advanceDJFast a b K u = advanceDJ a b K u := by
  unfold advanceDJFast advanceDJ tabulate
  apply List.map_congr_left
  intro dst _
  apply List.ext_getElem
  · simp [length_takePad]
  intro k hl hr
  have hk : k < K+1 := by simpa [length_takePad] using hl
  have h :
      lineAt (takePad (K+1) (sumLines (stages.map fun src =>
        sumLines ((stepWeights src dst).map fun w =>
          shiftLine (3-w.1) ((u[src.idx]?.getD []).map (jmonomial a b w.2)))))) k =
      lineAt ((List.range (K+1)).map fun d => (stages.map fun src =>
        ((stepWeights src dst).map fun w =>
          if 3-w.1 ≤ d then jmonomial a b w.2 (lookup u src (d-(3-w.1))) else 0).sum).sum) k := by
    rw [lineAt_takePad _ _ _ hk]
    simp_rw [lineAt_sumLines, lineAt_shiftLine, lineAt_monomial_map]
    simp only [lookup, lineAt, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
  simpa only [lineAt, List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr,
    Option.getD_some] using h

#print axioms advanceDJFast_eq

end LadderMark
