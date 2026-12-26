import RQuestion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic

/-! Properties of peak values and the least possible continuation. -/
noncomputable section
namespace Recharge
open Finset

variable {p : Box} {d e q : Path} {i j s t : ℕ} {u v : ℝ}

lemma peak_le : peak d t ≤ u ↔ 0 ≤ u ∧ ∀ j, j < t → d j ≤ u := by
  induction t with
  | zero => simp [peak]
  | succ t ih =>
    rw [peak, max_le_iff, ih]
    exact ⟨fun h => ⟨h.1.1, fun j hj => by
      rcases (show j ≤ t from Nat.le_of_lt_succ hj).eq_or_lt with rfl|lt
      · exact h.2
      · exact h.1.2 _ lt⟩, fun h =>
        ⟨⟨h.1, fun _ hj => h.2 _ (Nat.lt_succ_of_lt hj)⟩, h.2 _ (Nat.lt_succ_self _)⟩⟩

lemma peak_nn (d : Path) (t : ℕ) : 0 ≤ peak d t := (peak_le.mp le_rfl).1
lemma peak_at (d : Path) (h : i < t) : d i ≤ peak d t := (peak_le.mp le_rfl).2 _ h
lemma peak_mono (h : ∀ i, i < t → d i ≤ e i) : peak d t ≤ peak e t :=
  peak_le.mpr ⟨peak_nn _ _, fun i hi => (h i hi).trans (peak_at _ hi)⟩

lemma debit_mono (h : i < p.n) (hu : u ≤ v) : debit p i u ≤ debit p i v :=
  max_le_max (max_le_max hu (mul_le_mul_of_nonneg_left hu (p.eff i h).1.le)) le_rfl

lemma debit_pos_side (hi : i < p.n) (hu : 0 ≤ u) : debit p i u = u := by
  have h : p.r i * u ≤ u := mul_le_of_le_one_left hu (p.eff i hi).2
  rw [debit, max_eq_left h, max_eq_left ((neg_nonpos.mpr (p.rates i hi).1).trans hu)]

lemma debit_ge (p : Box) (i : ℕ) (u : ℝ) : u ≤ debit p i u :=
  le_trans (le_max_left _ _) (le_max_left _ _)

lemma debit_lip (hi : i < p.n) (hu : 0 ≤ u) (hv : 0 ≤ v) (x : ℝ) :
    debit p i (x-u) ≤ debit p i (x-v) + v := by
  apply le_trans (debit_mono hi (sub_le_self _ hu))
  have h : p.r i * v ≤ v := mul_le_of_le_one_left hv (p.eff i hi).2
  have h1 := le_max_left (max (x-v) (p.r i * (x-v))) (-p.charge i)
  have h2 := le_trans (le_max_right _ _) h1
  have h3 := le_max_right (max (x-v) (p.r i * (x-v))) (-p.charge i)
  have h4 := le_trans (le_max_left _ _) h1
  unfold debit
  exact max_le (max_le (by linarith only [h4]) (by linarith only [h, h2]))
    (by linarith only [h3,hv])

lemma feasible_mono (hf : Feasible p d q)
    (hd : ∀ i, i < p.n → e i ≤ d i) {w : Path}
    (hw : ∀ i, i < p.n → q i ≤ w i) : Feasible p e w := by
  obtain ⟨b,st,bnd,step⟩ := hf
  refine ⟨b,st,bnd,fun i hi => ?_⟩
  obtain ⟨a,h,c⟩ := step i hi
  have v := sub_le_sub (hd i hi) (hw i hi)
  exact ⟨a.trans (hw i hi), v.trans h, c.trans (sub_le_sub_left (debit_mono hi v) _)⟩

lemma full_buy (p : Box) (d : Path) : Feasible p d (fun _ => peak d p.n) := by
  refine ⟨fun _ => p.B,rfl,fun _ _ => ⟨p.capacity,le_rfl⟩,fun i hi =>
    ⟨peak_nn _ _, (sub_nonpos.mpr (peak_at d hi)).trans (p.rates i hi).2, ?_⟩⟩
  have h := debit_mono (p:=p) hi (sub_nonpos.mpr (peak_at d hi))
  rw [debit_pos_side hi le_rfl] at h
  linarith only [h]

lemma lower_allowed (p : Box) : Allowed p p.lo :=
  fun i hi => ⟨le_rfl,p.bounds i hi⟩

lemma finish_allowed (hd : Allowed p d) (i : ℕ) : Allowed p (finish p d i) := by
  intro j hj
  unfold finish
  split
  · exact hd j hj
  · exact lower_allowed p j hj

lemma finish_le (hd : Allowed p d) (i j : ℕ) (hj : j < p.n) :
    finish p d i j ≤ d j := by
  unfold finish
  split
  · exact le_rfl
  · exact (hd j hj).1

lemma policy_causal (p : Box) (g : Goal) (c : ℝ) : Causal p (policy p g c) := by
  intro d e _ _ i _ h
  have eq : finish p d i = finish p e i := by
    funext j
    unfold finish
    split
    · exact h _ ‹_›
    · rfl
  unfold policy
  rw [eq]

end Recharge
