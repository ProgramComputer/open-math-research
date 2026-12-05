import LadderPositive
import LadderRoots
import LadderProps
import PackingRecurrence
import LadderStatement
import Board

open Polynomial LadderThree OpenMathResearch.OrientedNegativeInterlace

namespace Ladder

theorem all_ladders (n : ℕ) :
    ∃ (r : Fin n → ℝ) (s : Fin (n+1) → ℝ),
    CompleteNegativeRoots (packingPolynomial n) r ∧
    CompleteNegativeRoots (packingPolynomial (n+1)) s ∧ Oriented r s :=
  root_induction packingPolynomial bound (fun i => (props ladder_rows i).1)
    (fun i => (props ladder_rows i).2.1) (fun i => (props ladder_rows i).2.2)
    bound_pos bound_mono (boundary ladder_rows) (gap_positive ladder_rows) n

private theorem injective_map {α β : Type*} {f : α → β}
    (hf : Function.Injective f) : Function.Injective (List.map f) := by
  intro l m h
  induction l generalizing m with
  | nil => simpa using h
  | cons a l ih =>
      cases m with
      | nil => simp at h
      | cons b m =>
          have h' := List.cons.inj h
          rw [hf h'.1, ih h'.2]

private theorem exists_list_preimage {α β : Type*} {f : α → β} (l : List β)
    (h : ∀ b ∈ l, ∃ a, f a = b) : ∃ k : List α, k.map f = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons b l ih =>
      obtain ⟨a, ha⟩ := h b (by simp)
      obtain ⟨k, hk⟩ := ih (fun c hc => h c (List.mem_cons_of_mem b hc))
      exact ⟨a :: k, by simp [ha, hk]⟩

private def boardEmbedding : Packing ↪ Board :=
  ⟨toBoard, injective_map (injective_map Piece.edges_injective)⟩

private theorem toBoard_exhausts {n : ℕ} {p : Board} (h : OnBoard n p) :
    ∃ q, toBoard q = p :=
  exists_list_preimage p fun b hb =>
    exists_list_preimage b fun e he => (validPlacedEdges_iff e).mp (board_valid h b hb e he)

private def boardSet (n : ℕ) : Finset Board :=
  (packings n emptyFrontier).toFinset.map boardEmbedding

private theorem mem_boardSet_iff (n : ℕ) (p : Board) : p ∈ boardSet n ↔ OnBoard n p := by
  rw [boardSet, Finset.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (onBoard_iff n q).mpr ((mem_packings_iff n emptyFrontier q).mp (List.mem_toFinset.mp hq))
  · intro hp
    obtain ⟨q, hq⟩ := toBoard_exhausts hp
    have hlegal := (onBoard_iff n q).mp (by simpa only [hq] using hp)
    exact ⟨q, List.mem_toFinset.mpr ((mem_packings_iff n emptyFrontier q).mpr hlegal), hq⟩

private theorem toBoard_pieceCount (p : Packing) :
    (toBoard p).flatten.length = pieceCount p := by
  induction p with
  | nil => rfl
  | cons b bs ih =>
      have htail : (List.map (List.map Piece.edges) bs).flatten.length = pieceCount bs := ih
      simp [toBoard, List.flatten_cons, pieceCount, htail]

theorem set_eq (n : ℕ) :
    LadderStatement.count (boardSet n) = packingPolynomial n := by
  unfold LadderStatement.count boardSet packingPolynomial packingSeries
  rw [Finset.sum_map, List.sum_toFinset _ (packings_nodup n emptyFrontier)]
  change ((packings n emptyFrontier).map (fun p => X ^ (toBoard p).flatten.length)).sum = _
  simp only [toBoard_pieceCount]

theorem original : LadderStatement.claim := by
  classical
  refine ⟨boardSet, mem_boardSet_iff, ?_⟩
  · intro n _
    obtain ⟨r,s,hr,hs,o⟩ := all_ladders n
    simp only [set_eq]
    refine ⟨fun i => -r i, fun i => -s i, hr.1, hs.1,
      fun _ _ h => neg_lt_neg (hr.2.1 h), fun _ _ h => neg_lt_neg (hs.2.1 h),
      fun i => neg_neg_of_pos (hr.2.2.1 i), fun i => neg_neg_of_pos (hs.2.2.1 i),
      hr.2.2.2, hs.2.2.2, fun i => ?_⟩
    exact ⟨neg_lt_neg (o.2 i i.succ rfl), neg_lt_neg (o.1 i i.castSucc rfl)⟩

#print axioms all_ladders
#print axioms original
#print original
end Ladder
