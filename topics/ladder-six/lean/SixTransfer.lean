import SixWeight
import SixGrid
import SixSum

namespace Six
open Polynomial
open scoped Classical
noncomputable section

def aggregate (s : ℕ) (f : State → Poly) (B : Piece) (x y : Site) : Poly :=
  ∑ A ∈ B.powerset, weight s f x y A

theorem aggregate_flip (s : ℕ) (f : State → Poly) (B : Piece) (x y : Site) :
    aggregate s f B x y = aggregate s (fun v => f v.flip) B y x :=
  Finset.sum_congr rfl (fun A _ => weight_flip s f x y A)

theorem aggregate_link (s : ℕ) (f : State → Poly) (B : Piece) (x y : Site) (he : (x,y) ∉ B) :
    aggregate s f (insert (x,y) B) x y = aggregate s (bridge s f) B x y := by
  unfold aggregate
  rw [sum_insert_edge B _ he]
  exact Finset.sum_congr rfl (fun A ha =>
    weight_link s f x y A (fun h => he ((Finset.mem_powerset.mp ha) h)))

theorem aggregate_move (s : ℕ) (f : State → Poly) (B : Piece) (x y z : Site)
    (hyx : y ≠ x) (hyz : y ≠ z) (hz : ¬ usesSite B z) :
    aggregate s f (insert (x,z) B) z y = aggregate s (move s f) B x y := by
  unfold aggregate
  rw [sum_insert_edge B _ (rail_fresh x hz)]
  apply Finset.sum_congr rfl
  intro A ha
  apply weight_move s f x y z A hyx hyz
  rintro ⟨e,he,ht⟩
  exact hz ⟨e, (Finset.mem_powerset.mp ha) he, ht⟩

theorem aggregate_step (s : ℕ) (f : State → Poly) (n : ℕ) :
    aggregate s f (grid (n+2)) (n+1,false) (n+1,true) =
      aggregate s (transfer s f) (grid (n+1)) (n,false) (n,true) := by
  rw [grid, rung, aggregate_link _ _ _ _ _ (rung_fresh n), aggregate_flip]
  have hb := bottom_fresh n
  unfold rail at hb ⊢
  rw [aggregate_move _ _ _ (n,true) (n+1,false) (n+1,true)
    (by simp) (by simp) hb, aggregate_flip]
  rw [aggregate_move _ _ _ (n,false) (n,true) (n+1,false)
    (by simp) (by simp) (top_fresh n)]
  rfl

theorem blocks_empty : blocks ∅ = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨e,he⟩ := ((blocks_valid ∅).1 a ha).nonempty
  exact Finset.notMem_empty _ (block_subset ha he)

theorem aggregate_empty (s : ℕ) (f : State → Poly) (x y : Site) :
    aggregate s f ∅ x y = f (.split 0 0) := by
  have e (v : Site) : part ∅ v = ∅ := part_empty (by simp [usesSite])
  simp [aggregate, weight, blocks_empty, Small, rest, observe, tied, e]

theorem aggregate_ladder (s n k : ℕ) :
    aggregate s (future s k) (grid (n+1)) (n,false) (n,true) =
      bridge s (future s (n+k)) (.split 0 0) := by
  induction n generalizing k with
  | zero =>
    simp only [Nat.zero_add]
    rw [grid, rung]
    exact (aggregate_link s (future s k) ∅ (0,false) (0,true) (by simp)).trans
      (aggregate_empty s (bridge s (future s k)) (0,false) (0,true))
  | succ n ih =>
    rw [aggregate_step, Nat.succ_add]
    exact ih (k+1)

/-- Equality of the transfer and the original packing polynomial at every cap and width. -/
theorem poly_output (s n : ℕ) : poly s n = output s n := by
  rw [poly_sum]
  cases n with
  | zero => simp [grid, blocks_empty, Small, output]
  | succ n =>
    rw [output]
    refine Eq.trans ?_ (aggregate_ladder s n 0)
    exact Finset.sum_congr rfl (fun A _ => (weight_finish s _ _ A).symm)

#print axioms poly_output
end
end Six
