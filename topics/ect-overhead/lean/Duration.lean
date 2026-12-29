import EctClaim
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ECT
open Kind
variable {n : ℕ} {u v : Slot} {j k : Kind}

lemma width_pos (hv : v.valid n) : 0 < v.width := by
  unfold Slot.width
  exact_mod_cast Finset.card_pos.mpr hv.2.1

lemma load_pos (hn : 0 < n) (j : Kind) : 0 < load n j := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  cases j <;> simp only [load] <;> positivity

lemma progress (hn : 0 < n) (hv : v.valid n) (j : Kind) :
    v.start < v.finish n j := by
  have h : 1 ≤ v.width := by
    unfold Slot.width
    exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr hv.2.1)
  unfold Slot.finish
  linarith [div_pos (load_pos hn j) (width_pos hv)]

lemma capacity (hu : u.valid n) (hv : v.valid n) (h : Apart n k u j v)
    (ha : v.start < u.finish n k) (hb : u.start < v.finish n j) :
    v.width + u.width ≤ 25 * (n : ℝ) := by
  have hd := (h.resolve_left (not_le.mpr ha)).resolve_left (not_le.mpr hb)
  have sub : v.cpu ∪ u.cpu ⊆ Finset.range (25*n) := Finset.union_subset hv.2.2 hu.2.2
  have hsize := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint hd.symm, Finset.card_range] at hsize
  unfold Slot.width
  exact_mod_cast hsize

/-- A square requirement has a unique best width when the start is fixed. -/
lemma fastest (hv : v.valid n) {w : ℝ} (hw : load n j = w^2) :
    v.start + 2*w - 1 ≤ v.finish n j ∧
    (v.finish n j ≤ v.start + 2*w - 1 → v.width = w) := by
  have hp := width_pos hv
  have ident : (v.finish n j - (v.start + 2*w - 1)) * v.width = (w-v.width)^2 := by
    unfold Slot.finish
    rw [hw]
    linarith [div_mul_cancel₀ (w^2) hp.ne']
  constructor
  · by_contra! hx
    have hc := mul_neg_of_neg_of_pos (sub_neg.mpr hx) hp
    rw [ident] at hc
    exact (sq_nonneg _).not_gt hc
  · intro hx
    have hc := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hp.le
    rw [ident] at hc
    nlinarith [sq_nonneg (w-v.width)]

/-- If at most h processors are available, compare the required work with
what even the widest such allocation can finish in time d minus one. -/
lemma tooSlow (hv : v.valid n) {h d : ℝ} (hc : v.width ≤ h)
    (hd : 2*h ≤ d) (hl : h*(d-h) < load n j) :
    v.start + d - 1 < v.finish n j := by
  have t : d - v.width < load n j / v.width := by
    apply (lt_div_iff₀ (width_pos hv)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ d-h-v.width by linarith)]
  unfold Slot.finish
  linarith

end ECT
