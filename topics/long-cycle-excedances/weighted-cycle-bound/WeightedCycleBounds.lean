import WeightedCycleCount
import WeightedCycleInduction
import WeightedCycleLower

open Finset
namespace OpenMathResearch.WeightedCycles

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem clipped_sum_ge_iff (w : ι → ℝ) (k : ℝ) (s : Finset ι)
    (hk : 0 ≤ k) (hw : ∀ x ∈ s, 0 ≤ w x) :
    k ≤ s.sum (fun x => min (w x) k) ↔ k ≤ s.sum w := by
  constructor
  · exact fun h => h.trans (sum_le_sum fun x _ => min_le_left (w x) k)
  · intro h
    by_cases big : ∃ x ∈ s, k ≤ w x
    · obtain ⟨x,hx,hbig⟩ := big
      calc
        k = min (w x) k := (min_eq_right hbig).symm
        _ ≤ s.sum (fun y => min (w y) k) :=
          single_le_sum (f := fun y => min (w y) k) (fun y hy => le_min (hw y hy) hk) hx
    push Not at big
    simpa only [sum_congr rfl (fun x hx => min_eq_left (big x hx).le)] using h

theorem count_clipped (w : ι → ℝ) (k : ℝ) (s : Finset ι)
    (hk : 0 ≤ k) (hw : ∀ x ∈ s, 0 ≤ w x) :
    count (fun x => min (w x) k) k s = count w k s := by
  classical
  unfold count
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro σ
  rw [acceptable_iff, acceptable_iff]
  apply forall_congr'
  intro a
  exact clipped_sum_ge_iff (fun x : s => w x.val) k _ hk (fun x _ => hw x x.property)

/-- The actual count of acceptable permutations on the specified labels. -/
theorem weighted_count_upper (w : ι → ℝ) {k : ℝ} (s : Finset ι)
    (hk : 0 < k) (hw : ∀ x ∈ s, 0 ≤ w x) (hs : s.Nonempty) :
    k * (count w k s : ℝ) ≤ ((s.card-1).factorial : ℝ) * s.sum w :=
  count_bound_of_recurrence w hk (count w k) (count_empty w k)
    (fun u => marked_cycle_recurrence w u hk) s hw hs

/-- Both constants apply to the clipped total of the real weights. -/
theorem weighted_count_sandwich (w : ι → ℝ) {k : ℝ} (s : Finset ι)
    (hk : 0 < k) (hw : ∀ x ∈ s, 0 ≤ w x) (hs : k ≤ s.sum w) :
    let m := s.sum (fun x => min (w x) k)
    ((s.card-1).factorial : ℝ) * m ≤ 3*k * (count w k s : ℝ) ∧
    k * (count w k s : ℝ) ≤ ((s.card-1).factorial : ℝ) * m := by
  dsimp only
  let v (x : ι) := min (w x) k
  have clipped (x : ι) (hx : x ∈ s) : 0 ≤ v x ∧ v x ≤ k :=
    ⟨le_min (hw x hx) hk.le, min_le_right _ _⟩
  have enough : k ≤ s.sum v := (clipped_sum_ge_iff w k s hk.le hw).mpr hs
  have ne : s.Nonempty := by
    by_contra! h
    simp [h] at hs
    linarith
  rw [← count_clipped w k s hk.le hw]
  exact ⟨lower_count_of_recurrence v hk (count v k) (count_empty v k)
      (fun u => marked_cycle_recurrence v u hk) s clipped enough,
    weighted_count_upper v s hk (fun x hx => (clipped x hx).1) ne⟩

#print axioms weighted_count_sandwich
end OpenMathResearch.WeightedCycles
