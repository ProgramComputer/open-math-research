import Ports
import TuzaLean.ScoreOptimal

/-!
Bridge between the simultaneous-switch proof and the root data supplied
by AaKanrui's Tuza development. Credit and pins are in verification.md.
-/
noncomputable section
namespace TuzaUniform.Bridge
open Tuza TuzaUniform.Switch
open scoped Classical BigOperators

variable {V I P R : Type*} {G : SimpleGraph V} {O A B K : Finset (Finset V)}

def enumeration (R : Type*) [Fintype R] : List R := Finset.univ.toList

theorem total_enumeration [Fintype R] (f : R → ℕ) :
    total (enumeration R) f = ∑ r, f r := Finset.sum_map_toList _ _

section Roots
variable (D : RootData P R) [Fintype R]

/-- Doubled outcome cost in the natural numbers. -/
theorem outcome_cost (s : P → Bool) :
    total (enumeration R) (fun r =>
      twiceCost (decide (D.paired r)) (D.fixed r) (D.occ s r)) =
    2 * D.pairedOccupied s + 2 * D.oneUnpaired s + 3 * D.saturated s := by
  rw [total_enumeration]
  have eq (r : R) : twiceCost (decide (D.paired r)) (D.fixed r) (D.occ s r) =
      2 * (if D.paired r then D.occ s r else 0) +
      2 * (if ¬D.paired r ∧ D.total s r = 1 then 1 else 0) +
      3 * (if D.total s r = 3 then 1 else 0) := by
    by_cases hp : D.paired r <;> by_cases h1 : D.fixed r + D.occ s r = 1 <;>
      by_cases h3 : D.fixed r + D.occ s r = 3 <;> simp [twiceCost, hp, RootData.total, h1, h3]
  simp only [eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    RootData.pairedOccupied, RootData.oneUnpaired, RootData.saturated, Nat.cast_id]

/-- Every defective double port occurs among the bad auxiliary edges. -/
theorem defect_control (s : P → Bool)
    (bad : 5 * (D.graph.bad s).card ≤ Fintype.card {r // D.Double r}) :
    5 * total (enumeration R) (fun r =>
      defect (decide (D.paired r)) (D.ports r).card (D.occ s r)) ≤
      total (enumeration R) (fun r => doublePort (decide (D.paired r)) (D.ports r).card) := by
  have sub : (Finset.univ.filter (fun r : R =>
      ¬D.paired r ∧ (D.ports r).card = 2 ∧ D.occ s r = 1)) ⊆ D.defects s := by
    intro r hr
    obtain ⟨_, hp, hi, ho⟩ := Finset.mem_filter.mp hr
    let e : {r // D.Double r} := ⟨r, hp, hi⟩
    have hn : ¬ D.graph.Good s e := by
      intro h
      have : D.occ s r = 0 ∨ D.occ s r = 2 := D.good_occ s e h
      omega
    exact Finset.mem_image.mpr ⟨e, D.graph.mem_bad.mpr hn, rfl⟩
  have hcard := Finset.card_le_card sub
  rw [RootData.defects, Finset.card_image_of_injective _ Subtype.val_injective] at hcard
  rw [Fintype.card_subtype] at bad
  unfold RootData.Double at bad
  rw [total_enumeration, total_enumeration]
  simp only [defect, doublePort, decide_eq_false_iff_not, Finset.sum_boole, Nat.cast_id]
  refine (Nat.mul_le_mul_left 5 hcard).trans ?_
  convert bad using 2 <;> congr

/-- Convert the supplied coupling to the precise complementary outcomes
required for one replacement set. -/
theorem complementary_of_scores [Fintype P] {score : ℕ}
    (bound : ∀ s, 2 * D.pairedOccupied s + 2 * D.oneUnpaired s + 3 * D.saturated s ≤ score) :
    Nonempty (Complementary (enumeration R) (fun r => decide (D.paired r))
      (fun r => (D.ports r).card) D.fixed score) := by
  obtain ⟨s, hs⟩ := D.graph.exists_coupling
  exact ⟨{
    left := D.occ s
    right := D.occ (RootData.rev s)
    complementary := D.both s
    leftCost := (outcome_cost D s).trans_le (bound s)
    rightCost := (outcome_cost D (RootData.rev s)).trans_le (bound _)
    bad := defect_control D s hs }⟩

end Roots

section Blocks
variable [Fintype I] (F : TetraFamily G O A B I) {ref : I × Bool → Bool}
    {P' : Finset (Finset V)}

/-- The retained packing B may already incorporate page replacements.
All its complementary outcomes are still compared to the score of the
original maximizer K. -/
theorem block_faces (best : ScoreOptimal G O A K) (hop : Optimal G O A P')
    (he : F.outcome ref = A ∪ P') :
    Nonempty (Complementary (enumeration ↥O)
      (fun r : ↥O => decide (r.val ∈ touched G O A))
      (fun r => (F.ports r).card)
      (fun r => (triangleEdges G r.val ∩ edges G B).card) (faceScore G O A (A ∪ K))) := by
  have hf := F.from_optimal hop he
  have hp : (fun r : ↥O => decide (r.val ∈ touched G O A)) =
      (fun r => decide ((F.roots hf).paired r)) := by
    funext r
    congr
  rw [hp]
  apply complementary_of_scores (F.roots hf)
  intro s
  have hi := F.paired_injection hf s (fun i => ⟨_, F.isPrivate s i, F.mark_owner s i⟩)
  have hbest := best.best _ (F.global_optimal_all hop he s)
  have ha : A ⊆ F.outcome s := F.pages.trans Finset.subset_union_left
  rw [Finset.union_sdiff_of_subset ha] at hbest
  rw [F.oneUnpaired_eq, F.saturated_eq]
  apply le_trans _ hbest
  unfold faceScore
  omega

theorem port_count (ho : F.Optimal ref) :
    total (enumeration ↥O) (fun r => (F.ports r).card) = 4 * Fintype.card I := by
  rw [total_enumeration]
  have h := (F.roots ho).count_ports
  rw [Fintype.card_prod, Fintype.card_bool] at h
  change (∑ r, (F.ports r).card) = 2 * (Fintype.card I * 2) at h
  omega

end Blocks
end TuzaUniform.Bridge
