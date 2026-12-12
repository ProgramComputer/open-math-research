import MarkedInverse

open scoped Classical

namespace LadderMark
open Six

noncomputable def traces : (n : ℕ) → Finset (Trace n)
  | 0 => (Finset.univ : Finset (Mask × Bool)).image fun m => .initial m.1 m.2
  | n+1 => (traces n ×ˢ (Finset.univ : Finset (Mask × Choice))).image
      fun e => .extend e.1 e.2.1 e.2.2

theorem mem_traces {n : ℕ} (tr : Trace n) : tr ∈ traces n := by
  induction tr with
  | initial m r => exact Finset.mem_image.mpr ⟨(m,r),Finset.mem_univ _,rfl⟩
  | extend tr m c ih =>
    exact Finset.mem_image.mpr ⟨(tr,m,c),Finset.mem_product.mpr ⟨ih,Finset.mem_univ _⟩,rfl⟩

def Trace.finish {n : ℕ} (tr : Trace n) : Option Weight :=
  tr.run.bind fun s =>
    match terminal s.front with
    | [w] => some (s.weight.1 + w.1,s.weight.2 + w.2)
    | _ => none

theorem Trace.finish_iff {n : ℕ} {tr : Trace n} {k : Weight} :
    tr.finish = some k ↔ ∃ s w, tr.run = some s ∧ terminal s.front = [w] ∧
      (s.weight.1 + w.1,s.weight.2 + w.2) = k := by
  cases hRun : tr.run with
  | none => simp [Trace.finish,hRun]
  | some s =>
    cases hFinish : terminal s.front with
    | nil => simp [Trace.finish,hRun,hFinish]
    | cons w ws =>
      obtain ⟨a,b⟩ := w
      cases ws <;> simp [Trace.finish,hRun,hFinish]

noncomputable def acceptedTraces (n : ℕ) : Finset (Trace n) :=
  (traces n).filter fun tr => ∃ k : Weight, tr.finish = some k ∧ 0 < k.1

theorem mem_acceptedTraces {n : ℕ} {tr : Trace n} :
    tr ∈ acceptedTraces n ↔ ∃ k : Weight, tr.finish = some k ∧ 0 < k.1 := by
  simp [acceptedTraces,mem_traces]

theorem Trace.finish_encode {R W : Piece} {n : ℕ}
    (hR : R ⊆ grid (n+1)) (hW : W ⊆ grid (n+1)) (hConn : Connected R)
    (hDis : ¬ meets R W) :
    (encode R W n).finish = some (R.card,(blocks W).card) := by
  have hRun := run_encode hR hW hConn hDis n
  rw [prefix_of_full_grid hR,prefix_of_full_grid hW] at hRun
  obtain ⟨w,hF,hTotal⟩ := terminal_literal (n := n) hConn hDis
  refine Trace.finish_iff.mpr ⟨_, w, hRun, hF, ?_⟩
  rw [(terminal_weight hF).1, Nat.add_zero, ← hTotal]

theorem Trace.finish_data {n : ℕ} {tr : Trace n} {k : Weight}
    (hk : tr.finish = some k) (hPos : 0 < k.1) :
    (tr.piece true,tr.piece false) ∈ coloredSubsets (grid (n+1)) ∧
    encode (tr.piece true) (tr.piece false) n = tr ∧
    k = ((tr.piece true).card,(blocks (tr.piece false)).card) := by
  obtain ⟨s,w,hRun,hF,hW⟩ := Trace.finish_iff.mp hk
  have hWeight := hW.symm.trans (tr.terminal_geometry hRun hF)
  have hRPos : (tr.piece true).Nonempty := Finset.card_pos.mp (by
    simpa only [hWeight] using hPos)
  have hs : 0 < s.weight.1 := by
    simpa only [← hW,(terminal_weight hF).1,Nat.add_zero] using hPos
  exact ⟨mem_coloredSubsets.mpr ⟨tr.piece_subset_grid true,tr.piece_subset_grid false,
      tr.run_red_connected hRun hF hs,tr.run_disjoint hRun⟩,
    tr.accepted_encode hRun hF hRPos,hWeight⟩

/-- Reindex any function of the two final exponents between positive
accepted traces and the literal marked-component colorings. -/
theorem sum_acceptedTraces_eq_coloredSubsets {R : Type*} [AddCommMonoid R]
    (n : ℕ) (f : ℕ → ℕ → R) :
    (∑ tr ∈ acceptedTraces n, (tr.finish.map fun k => f k.1 k.2).getD 0) =
      ∑ q ∈ coloredSubsets (grid (n+1)), f q.1.card (blocks q.2).card := by
  apply Finset.sum_bij (fun tr _ => (tr.piece true,tr.piece false))
  · intro tr h
    obtain ⟨k,hk,hp⟩ := mem_acceptedTraces.mp h
    exact (tr.finish_data hk hp).1
  · intro tr ht u hu he
    obtain ⟨k,hk,hp⟩ := mem_acceptedTraces.mp ht
    obtain ⟨l,hl,hq⟩ := mem_acceptedTraces.mp hu
    have hr : tr.piece true = u.piece true := congrArg Prod.fst he
    have hw : tr.piece false = u.piece false := congrArg Prod.snd he
    rw [← (tr.finish_data hk hp).2.1, ← (u.finish_data hl hq).2.1,hr,hw]
  · rintro ⟨R,W⟩ h
    obtain ⟨hr,hw,hc,hd⟩ := mem_coloredSubsets.mp h
    refine ⟨encode R W n,mem_acceptedTraces.mpr ⟨_,Trace.finish_encode hr hw hc hd,
      Finset.card_pos.mpr hc.nonempty⟩,?_⟩
    obtain ⟨h₁,h₂⟩ := encode_recovers_prefixes hr hw hd n
    exact Prod.ext (h₁.trans (prefix_of_full_grid hr)) (h₂.trans (prefix_of_full_grid hw))
  · intro tr ht
    obtain ⟨k,hk,hp⟩ := mem_acceptedTraces.mp ht
    simp [hk,(tr.finish_data hk hp).2.2]

theorem markedAtSize_eq_acceptedTraces (R : Type*) [Ring R] (n k : ℕ) :
    markedAtSize R (grid (n+1)) k = ∑ tr ∈ acceptedTraces n,
      (tr.finish.map fun w => if w.1 = k then (-1 : R)^w.2 else 0).getD 0 := by
  rw [markedAtSize_eq_coloredSubsets]
  exact (sum_acceptedTraces_eq_coloredSubsets n
    (fun red white => if red = k then (-1 : R)^white else 0)).symm

#print axioms sum_acceptedTraces_eq_coloredSubsets
#print axioms markedAtSize_eq_acceptedTraces

end LadderMark
