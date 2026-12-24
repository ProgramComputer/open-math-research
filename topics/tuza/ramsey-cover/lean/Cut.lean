import Threshold
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped Classical
namespace TriangleThreshold
open Finset
noncomputable section
variable {V E : Type*} {G : Graph V E} {N t i : ℕ} {w : E → ℕ}


def crosses (G : Graph V E) (C : Finset V) (e : E) : Prop :=
  (G.left e ∈ C) ≠ (G.right e ∈ C)

def turn (x : V) (C : Finset V) := if x ∈ C then C.erase x else insert x C

private lemma turn_twice (x : V) (C : Finset V) : turn x (turn x C) = C := by
  by_cases h : x ∈ C <;> simp [turn, h]

private lemma change {S : Finset V} {C : Finset V} {x : V} (hx : x ∈ S)
    (h : C ∈ S.powerset) : turn x C ∈ S.powerset := by
  rw [mem_powerset] at *
  unfold turn
  split
  · exact Subset.trans (erase_subset _ _) h
  · exact insert_subset hx h

private lemma flips {e : E} (he : e ∈ G.edges) (C : Finset V) :
    crosses G (turn (G.left e) C) e ↔ ¬ crosses G C e := by
  have h := (G.different e he).symm
  by_cases hl : G.left e ∈ C <;> by_cases hr : G.right e ∈ C <;>
    simp [crosses, turn, hl, hr, h]

lemma count_pred {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card = ∑ x ∈ S, if p x then 1 else 0 := by
  simp

private lemma balance {e : E} {S : Finset V} (he : e ∈ G.edges) (hs : G.left e ∈ S) :
    2 * (∑ C ∈ S.powerset, if crosses G C e then 1 else 0) = S.powerset.card := by
  let p := fun C => crosses G C e
  have h : (S.powerset.filter p).card =
      (S.powerset.filter (fun C => ¬p C)).card := by
    refine card_bij' (fun C _ => turn (G.left e) C) (fun C _ => turn (G.left e) C)
      ?_ ?_ (fun C _ => turn_twice _ _) (fun C _ => turn_twice _ _)
    · intro C hC
      exact mem_filter.mpr ⟨change hs (mem_filter.mp hC).1, fun h' =>
        ((flips he C).mp h') (mem_filter.mp hC).2⟩
    · intro C hC
      exact mem_filter.mpr ⟨change hs (mem_filter.mp hC).1,
        (flips he C).mpr (mem_filter.mp hC).2⟩
  have eq := card_filter_add_card_filter_not (s := S.powerset) p
  rw [← h, count_pred] at eq
  exact (two_mul _).trans eq

/-- A cut meets at least half the edge copies of an arbitrary subfamily. -/
lemma cut {S : Finset E} (hs : S ⊆ G.edges) :
    ∃ C : Finset V, S.card ≤ 2 * (S.filter (crosses G C)).card := by
  let U := S.image G.left
  by_contra! h
  have hin : U.powerset.Nonempty := ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have hl := sum_lt_sum_of_nonempty hin (fun C _ => h C)
  simp only [count_pred, ← mul_sum] at hl
  rw [sum_comm, mul_sum, sum_const_nat (m := U.powerset.card)
    (fun e he => balance (hs he) (mem_image_of_mem G.left he)),
    sum_const_nat (m := S.card) (fun _ _ => rfl), mul_comm] at hl
  exact lt_irrefl _ hl

lemma two_colors {C : Finset V} {e f g : E} (T : Triangle G e f g)
    (p : crosses G C e) (q : crosses G C f) (r : crosses G C g) : False := by
  obtain ⟨a,b,c,he,hf,hg⟩ := T
  unfold crosses at *
  unfold Pair at *
  grind

end
end TriangleThreshold
