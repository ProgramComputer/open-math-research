import BoardSpec

namespace LadderThree

private def prior (f : Frontier) : ℕ → Mask
  | 0 => f.1
  | 1 => f.2.1
  | 2 => f.2.2
  | _ => .empty

private def Fits (n : ℕ) (f : Frontier) (p : Packing) : Prop :=
  ∀ j row, bit (prior f j) row + covers (toBoard p) j row ≤ if j < n then 1 else 0

private theorem split_bits (a b : Mask) :
    a.separated b = true ↔ ∀ r, bit a r + bit b r ≤ 1 := by
  cases a <;> cases b <;> decide

private theorem join_bits (a b : Mask) (h : a.separated b = true) (r : Bool) :
    bit (a.union b) r = bit a r + bit b r := by
  cases a <;> cases b <;> cases r <;> first | rfl | contradiction

private theorem sites_map (b : Batch) : sites (b.map Piece.edges) = batchFootprint b := by
  induction b with
  | nil => rfl
  | cons p b ih => simp only [List.map_cons, sites, Piece.edges_footprint, ih, batchFootprint]

private theorem ordered_map (b : Batch) :
    orderedBatch (b.map Piece.edges) ↔ batchWellFormed b = true := by
  rcases b with _ | ⟨p, _ | ⟨q, _ | ⟨r, rs⟩⟩⟩ <;>
    simp [orderedBatch, batchWellFormed, Piece.edges_footprint, and_assoc]

private theorem advance_bit {f : Frontier} {b : Batch} (h : clears f b = true) (j : ℕ) (r : Bool) :
    bit (prior (advance f b) j) r =
    bit (prior f (j+1)) r + bit (column (batchFootprint b) (j+1)) r := by
  simp only [clears, Bool.and_eq_true] at h
  rcases j with _ | _ | _ | j
  · exact join_bits _ _ h.1.2 r
  · exact join_bits _ _ h.2 r
  · exact (Nat.zero_add _).symm
  · rfl

private theorem fits_cons (n : ℕ) (f : Frontier) (b : Batch) (p : Packing) :
    Fits (n+1) f (b :: p) ↔ clears f b = true ∧ Fits n (advance f b) p := by
  constructor
  · intro h
    have lo (r : Bool) := h 0 r
    have hi (j : ℕ) (r : Bool) := h (j+1) r
    simp only [toBoard, List.map_cons, covers, sites_map, Nat.zero_lt_succ, if_true] at lo hi
    have hs (j : ℕ) (r : Bool) :
        bit (prior f (j+1)) r + bit (column (batchFootprint b) (j+1)) r ≤ 1 := by
      have := hi j r
      split at this <;> omega
    have hc : clears f b = true := by
      simp only [clears, Bool.and_eq_true, split_bits]
      exact ⟨⟨lo, hs 0⟩, hs 1⟩
    refine ⟨hc, ?_⟩
    intro j r
    rw [advance_bit hc, Nat.add_assoc]
    simpa only [toBoard, Nat.succ_lt_succ_iff] using hi j r
  · rintro ⟨hc,h⟩ (_ | j) r
    · simp only [clears, Bool.and_eq_true, split_bits] at hc
      simpa only [toBoard, List.map_cons, covers, sites_map, Nat.zero_lt_succ, if_true] using
        (show bit (prior f 0) r + bit (column (batchFootprint b) 0) r ≤ 1 from hc.1.1 r)
    · have hh := h j r
      rw [advance_bit hc, Nat.add_assoc] at hh
      simpa only [toBoard, List.map_cons, covers, sites_map, Nat.succ_lt_succ_iff] using hh

private theorem mask_zero (m : Mask) (h : ∀ r, bit m r ≤ 0) : m = .empty := by
  have a := h true
  have b := h false
  cases m <;> first | rfl | contradiction

private theorem legal_global (n : ℕ) (f : Frontier) (p : Packing) :
    LegalPacking n f p ↔ p.length = n ∧ (∀ b ∈ p, batchWellFormed b = true) ∧ Fits n f p := by
  induction n generalizing f p with
  | zero =>
    cases p with
    | cons => simp [LegalPacking]
    | nil =>
      simp only [LegalPacking, List.length_nil, List.not_mem_nil, false_implies,
        implies_true, true_and]
      constructor
      · rintro rfl j r
        rcases j with _ | _ | _ | j <;> exact Nat.zero_le _
      · intro h
        have z (j : ℕ) : prior f j = .empty := mask_zero _ (fun r => by
          simpa [toBoard, covers] using h j r)
        exact Prod.ext (z 0) (Prod.ext (z 1) (z 2))
  | succ n ih =>
    cases p with
    | nil => simp [LegalPacking]
    | cons b p =>
      simp only [LegalPacking, ih, List.length_cons, Nat.succ.injEq, List.forall_mem_cons,
        fits_cons]
      tauto

theorem onBoard_iff (n : ℕ) (p : Packing) :
    OnBoard n (toBoard p) ↔ LegalPacking n emptyFrontier p := by
  rw [legal_global]
  have z (j : ℕ) (r : Bool) : bit (prior emptyFrontier j) r = 0 := by
    rcases j with _ | _ | _ | j <;> rfl
  simp only [OnBoard, Fits, z, Nat.zero_add]
  simp only [toBoard, List.length_map, List.forall_mem_map, ordered_map, Piece.edges_valid, implies_true, true_and]

#print axioms onBoard_iff
end LadderThree
