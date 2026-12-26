import BHarmonic

/-! The current slot has unit slope in the interval constraint.
Its slope in the online withdrawal can be smaller. -/
noncomputable section
namespace Shaving
open Finset

variable {s t i : ℕ} {w x y : ℕ → ℝ} {B : ℝ}

/-- Charge the current demand gap directly, then allocate a fraction of
the common budget. -/
private lemma one_charge {u W A c v : ℝ} (hw : 0 ≤ u) (hW : 0 ≤ W) (hc : 0 ≤ c)
    (h : (1+W)*v ≤ A + c) : u*v ≤ u/(1+W)*A + u*c := by
  have hd : 0 < 1+W := by linarith
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left h hw, mul_nonneg (mul_nonneg hw hc) hW]

lemma weighted (st : s < t) (hb : 0 ≤ B) (h1 : w s = 1)
    (hw : ∀ i ∈ Ico s t, 0 ≤ w i ∧ w i ≤ 1)
    (hx : ∀ i ∈ Ico s t, 0 ≤ x i)
    (hp : ∀ i ∈ Ico s t, (1 + ∑ j ∈ Ico s i, w j) * y i ≤
       B + (∑ j ∈ Ico s i, w j * x j) + x i) :
    ∑ i ∈ Ico s t, w i * y i ≤ harmonic (t-s) * (B + ∑ i ∈ Ico s t, w i * x i) := by
  let A := B + ∑ i ∈ Ico s t, w i * x i
  let c := fun i => w i / (1 + ∑ j ∈ Ico s i, w j)
  have hprod : ∀ i ∈ Ico s t, 0 ≤ w i * x i :=
    fun i hi => mul_nonneg (hw i hi).1 (hx i hi)
  have hA : 0 ≤ A := add_nonneg hb (sum_nonneg hprod)
  have sub (i : ℕ) (hi : i ≤ t) : Ico s i ⊆ Ico s t := by
    intro j hj
    exact mem_Ico.mpr ⟨(mem_Ico.mp hj).1, (mem_Ico.mp hj).2.trans_le hi⟩
  have first : w s * y s ≤ B + w s * x s := by
    have h := hp s (mem_Ico.mpr ⟨le_rfl,st⟩)
    simpa [h1] using h
  have later : ∀ i ∈ Ico (s+1) t, w i*y i ≤ c i*A + w i*x i := by
    intro i hi
    have hit := (mem_Ico.mp hi).2
    have him : i ∈ Ico s t :=
      mem_Ico.mpr ⟨le_trans (Nat.le_succ s) (mem_Ico.mp hi).1,hit⟩
    apply one_charge (hw i him).1 (sum_nonneg fun j hj => (hw j (sub i hit.le hj)).1)
      (hx i him)
    refine le_trans (hp i him) (add_le_add (add_le_add le_rfl ?_) le_rfl)
    exact sum_le_sum_of_subset_of_nonneg (sub i hit.le) fun j hj _ => hprod j hj
  have tail : (∑ i ∈ Ico (s+1) t, c i) ≤ harmonic (t-s) - 1 := by
    have h : (∑ i ∈ Ico s t, c i) ≤ harmonic (t-s) := by
      rw [harm_eq]
      exact charge_sum w s t st.le 1 zero_lt_one hw
    rw [inc_bot c st] at h
    have hc : c s = 1 := by simp [c,h1]
    linarith
  have last := mul_le_mul_of_nonneg_right tail hA
  rw [sum_mul] at last
  have a : A = B + (w s * x s + ∑ i ∈ Ico (s+1) t, w i * x i) :=
    congrArg (B + ·) (inc_bot (fun i => w i * x i) st)
  have h := sum_le_sum later
  rw [sum_add_distrib] at h
  change _ ≤ harmonic (t-s) * A
  rw [inc_bot _ st]
  linarith only [first,h,last,a]

end Shaving
