import MarkedStage
import MarkedReindex
import LiteralMarkedPolynomial

open scoped Classical

namespace LadderMark

open Polynomial

noncomputable def weightPoly {R : Type*} [CommSemiring R] (t : R) (w : Weight) : R[X] :=
  C (t ^ w.2) * X ^ w.1

private theorem weightPoly_add {R : Type*} [CommSemiring R] (t : R) (a b : Weight) :
    weightPoly t (a.1 + b.1, a.2 + b.2) = weightPoly t b * weightPoly t a := by
  simp only [weightPoly,pow_add,C_mul]
  ac_rfl

private theorem sum_filterMap_option {α β M : Type*} [AddCommMonoid M]
    (l : List α) (f : α → Option β) (g : β → M) :
    ((l.filterMap f).map g).sum = (l.map fun a => ((f a).map g).getD 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hf : f a <;> simp [hf,ih]

private theorem sum_initialAt {R : Type*} [CommSemiring R] (t : R) (dst : Stage) :
    (∑ mr : Mask × Bool, (((startAt mr).bind (selectWeight dst)).map (weightPoly t)).getD 0) =
    ((startWeights dst).map (weightPoly t)).sum := by
  have hFin : (Finset.univ : Finset (Mask × Bool)) = initialInputs.toFinset := by
    ext mr
    simp [mem_initialInputs]
  rw [hFin,List.sum_toFinset _ initialInputs_nodup,← sum_filterMap_option]
  exact ((initial_stage dst).map (weightPoly t)).sum_eq

private theorem sum_nextAt {R : Type*} [CommSemiring R] (t : R) (old : Snapshot)
    (dst src : Stage) (hs : old.stage = some src) :
    (∑ mc : Mask × Choice, (((nextAt old mc).bind (selectWeight dst)).map
        (weightPoly t)).getD 0) =
      ((stepWeights src dst).map (weightPoly t)).sum * weightPoly t old.weight := by
  have hFin : (Finset.univ : Finset (Mask × Choice)) = stepInputs.toFinset := by
    ext mc
    simp [mem_stepInputs]
  have hNorm (mc : Mask × Choice) :
      (((nextAt old mc).bind (selectWeight dst)).map (weightPoly t)).getD 0 =
      (((nextAt ⟨old.phase,old.front,(0,0)⟩ mc).bind (selectWeight dst)).map
        (weightPoly t)).getD 0 * weightPoly t old.weight := by
    cases hp : old.phase.next mc.1 with
    | none => simp [nextAt,hp]
    | some p =>
      cases ht : step old.front mc.1 mc.2 with
      | none => simp [nextAt,hp,ht]
      | some dw =>
        simp only [nextAt,hp,ht,Option.bind_some,Option.map_some,selectWeight,Snapshot.stage,
          Snapshot.addWeight,Nat.zero_add]
        by_cases hc : compress p dw.1 = some dst <;> simp [hc,weightPoly_add]
  simp only [hNorm, ← Finset.sum_mul]
  rw [hFin,List.sum_toFinset _ stepInputs_nodup,← sum_filterMap_option]
  rw [((step_stage hs dst).map (weightPoly t)).sum_eq]

noncomputable def traceRow {R : Type*} [CommSemiring R] (t : R) (n : ℕ) (dst : Stage) : R[X] :=
  ∑ tr ∈ traces n, ((tr.run.bind (selectWeight dst)).map (weightPoly t)).getD 0

private theorem stage_group {R : Type*} [CommSemiring R] (t : R) (n : ℕ)
    (F : Stage → R[X]) :
    (∑ src ∈ stages.toFinset, F src * traceRow t n src) =
    ∑ tr ∈ traces n, (match tr.run with
      | none => 0
      | some s => (s.stage.map fun src => F src * weightPoly t s.weight).getD 0) := by
  simp only [traceRow,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro tr _
  cases hr : tr.run with
  | none => simp
  | some s =>
    cases e : s.stage with
    | none => simp [selectWeight,e]
    | some src =>
      have hPoint (a : Stage) : F a * (((some s).bind (selectWeight a)).map
          (weightPoly t)).getD 0 =
          if src = a then F a * weightPoly t s.weight else 0 := by
        simp only [Option.bind_some,selectWeight,e,Option.some.injEq]
        split <;> simp
      simp only [hPoint]
      rw [Finset.sum_ite_eq]
      simp [mem_stages,e]

theorem traceRow_eq_rowU {R : Type*} [CommSemiring R] (t : R) (n : ℕ) (dst : Stage) :
    traceRow t n dst = rowU t n dst := by
  induction n generalizing dst with
  | zero =>
    unfold traceRow
    rw [traces,Finset.sum_image]
    · exact sum_initialAt t dst
    · intro a _ b _ e
      cases a
      cases b
      cases e
      rfl
  | succ n ih =>
    let F (src : Stage) := ((stepWeights src dst).map (weightPoly t)).sum
    have hp : rowU t (n+1) dst = ∑ src ∈ stages.toFinset, F src * traceRow t n src := by
      rw [List.sum_toFinset _ stages_nodup]
      simp only [F,ih,rowU,List.sum_map_mul_right]
      rfl
    rw [hp,stage_group]
    unfold traceRow
    rw [traces,Finset.sum_image,Finset.sum_product]
    · apply Finset.sum_congr rfl
      intro tr _
      cases e : tr.run with
      | none => simp [Trace.run,e]
      | some s =>
        have hs := stage_compatible e
        cases h : s.stage with
        | none => simp [h] at hs
        | some src =>
          simp only [Trace.run,e,Option.bind_some]
          change (∑ mc : Mask × Choice, (((nextAt s mc).bind (selectWeight dst)).map
            (weightPoly t)).getD 0) = (s.stage.map fun src => F src * weightPoly t s.weight).getD 0
          rw [h]
          exact sum_nextAt t s dst src h
    · intro a _ b _ e
      obtain ⟨a,m,c⟩ := a
      obtain ⟨b,m',c'⟩ := b
      cases e
      rfl

private def restrictedFinish {n : ℕ} (tr : Trace n) : Option Weight :=
  tr.run.bind fun s =>
    match finishAt s.phase s.front with
    | [w] => some (s.addWeight w)
    | _ => none

private theorem sum_finishAt {R : Type*} [CommSemiring R] (t : R) (s : Snapshot)
    (src : Stage) (hs : s.stage = some src) :
    (match finishAt s.phase s.front with
      | [w] => weightPoly t (s.addWeight w)
      | _ => 0) =
      ((finishWeights src).map (weightPoly t)).sum * weightPoly t s.weight := by
  rw [← ((finish_stage hs).map (weightPoly t)).sum_eq]
  cases hF : terminal s.front with
  | nil => simp [finishAt,hF]
  | cons w ws =>
    have hEmpty : ws = [] := by
      unfold terminal at hF
      split at hF <;> simp_all
    subst ws
    by_cases hp : s.phase = .before <;> simp [finishAt,hp,hF,Snapshot.addWeight,weightPoly_add]

theorem markedU_eq_sum_restrictedFinish {R : Type*} [CommSemiring R] (t : R) (n : ℕ) :
    markedU t n =
      ∑ tr ∈ traces n, ((restrictedFinish tr).map (weightPoly t)).getD 0 := by
  let F (src : Stage) := ((finishWeights src).map (weightPoly t)).sum
  have hp : markedU t n = ∑ src ∈ stages.toFinset, F src * traceRow t n src := by
    rw [List.sum_toFinset _ stages_nodup]
    simp only [F,traceRow_eq_rowU,markedU,List.sum_map_mul_right]
    rfl
  rw [hp,stage_group]
  apply Finset.sum_congr rfl
  intro tr _
  cases hr : tr.run with
  | none => simp [restrictedFinish,hr]
  | some s =>
    have hs := stage_compatible hr
    cases h : s.stage with
    | none => simp [h] at hs
    | some src =>
      simp only [h,restrictedFinish,hr,Option.bind_some,Option.map_some,Option.getD_some]
      rw [← sum_finishAt t s src h]
      cases hF : finishAt s.phase s.front with
      | nil => rfl
      | cons w ws => cases ws <;> rfl

private theorem coeff_restrictedFinish {R : Type*} [CommSemiring R] (t : R)
    {n k : ℕ} (hk : 0 < k) (tr : Trace n) :
    (((restrictedFinish tr).map (weightPoly t)).getD 0).coeff k =
      ((tr.finish.map fun w => if w.1 = k then t ^ w.2 else 0)).getD 0 := by
  cases hRun : tr.run with
  | none => simp [Trace.finish,restrictedFinish,hRun]
  | some s =>
    cases hF : terminal s.front with
    | nil => simp [Trace.finish,restrictedFinish,hRun,finishAt,hF]
    | cons w ws =>
      have hEmpty : ws = [] := by
        unfold terminal at hF
        split at hF <;> simp_all
      subst ws
      by_cases hPhase : s.phase = .before
      · have hg := congrArg Prod.fst (tr.run_geometry hRun).2
        have hz := (tr.run_red_invariant hRun).1 hPhase
        simp only [hz,Finset.card_empty] at hg
        simp [Trace.finish,restrictedFinish,hRun,hF,finishAt,hPhase,hg,
          (terminal_weight hF).1, Nat.ne_of_lt hk]
      · simp only [Trace.finish,restrictedFinish,hRun,hF,finishAt,if_neg hPhase,
          Option.bind_some,Option.map_some,Option.getD_some,Snapshot.addWeight,
          weightPoly,coeff_C_mul_X_pow]
        by_cases he : s.weight.1 + w.1 = k
        · simp [he]
        · simp [he,Ne.symm he]

theorem coeff_markedU_eq_acceptedTraces {R : Type*} [CommSemiring R] (t : R)
    (n k : ℕ) (hk : 0 < k) :
    (markedU t n).coeff k =
      ∑ tr ∈ acceptedTraces n, (tr.finish.map fun w => if w.1 = k then t ^ w.2 else 0).getD 0 := by
  rw [markedU_eq_sum_restrictedFinish,finsetSum_coeff,acceptedTraces,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro tr _
  rw [coeff_restrictedFinish t hk]
  split
  · rfl
  · rename_i h
    cases hFinish : tr.finish with
    | none => rfl
    | some w =>
      have hNo : w.1 ≠ k := fun e => h ⟨w,hFinish,by omega⟩
      simp [hNo]

/-- Every positive marked coefficient of the compressed transfer counts
the original ladder graphs with the same unmarked component weight. -/
theorem coeff_markedU_eq_markedAtSizeValue {R : Type*} [CommSemiring R]
    (t : R) (n k : ℕ) (hk : 0 < k) :
    (markedU t n).coeff k = Six.markedAtSizeValue t (Six.grid (n+1)) k := by
  rw [coeff_markedU_eq_acceptedTraces t n k hk]
  let f (red white : ℕ) := if red = k then t ^ white else 0
  exact (sum_acceptedTraces_eq_coloredSubsets n f).trans
    (Six.marked_sum_eq_coloredSubsets (Six.grid (n+1)) f).symm

#print axioms markedU_eq_sum_restrictedFinish
#print axioms coeff_markedU_eq_markedAtSizeValue

end LadderMark
