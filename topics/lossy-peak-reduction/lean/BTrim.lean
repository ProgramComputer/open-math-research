import BState

/-! The actual amount bought can be smaller than the planned one.
Prove that trimming changes neither the usable energy nor feasibility. -/

noncomputable section
namespace Shaving
open Finset

variable {p : Data} {s t i : ℕ} {a : Rule} {z : Bool}

lemma floor_le {v u : ℝ} (h : u ≤ v) (hz : z = true → 0 ≤ v) : floorAt z u ≤ v := by
  cases z
  · exact h
  · exact max_le (hz rfl) h

lemma floor_nonneg (u : ℝ) : 0 ≤ floorAt true u := le_max_left _ _

lemma floor_mono (z : Bool) : Monotone (floorAt z) := by
  intro x y h
  exact floor_le (h.trans (floor_ge z y)) (fun hz => by rw [hz]; exact floor_nonneg _)

private lemma filled {B b d r q : ℝ} (hr : 0 < r ∧ r ≤ 1)
    (hb : b ≤ B) (h : d + (B-b)/r ≤ q) :
    min B (b - debit r (d-q)) = B := by
  have hd : 0 ≤ (B-b)/r := div_nonneg (sub_nonneg.mpr hb) hr.1.le
  have hv : d-q ≤ 0 := by linarith
  have e : debit r (d-q) = r*(d-q) :=
    max_eq_right (by linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.2) hv])
  have hm := (div_le_iff₀ hr.1).mp (show (B-b)/r ≤ q-d by linarith)
  rw [e]
  exact min_eq_left (by linarith)

lemma trimmed {B b d r u : ℝ} (z : Bool) (hr : 0 < r ∧ r ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ B) (safe : debit r (d-floorAt z u) ≤ b) :
    let q := floorAt z (max (d-b) (min u (d+(B-b)/r)))
    q ≤ floorAt z u ∧ min B (b-debit r (d-floorAt z u)) = min B (b-debit r (d-q)) := by
  let L := d+(B-b)/r
  have low : d-b ≤ floorAt z u := by
    have h := (le_max_left _ _).trans safe
    linarith
  have up : floorAt z (max (d-b) (min u L)) ≤ floorAt z u :=
    floor_le (max_le low ((min_le_left _ _).trans (floor_ge _ _))) (by
      rintro rfl
      exact floor_nonneg _)
  refine ⟨up, ?_⟩
  rcases le_total u L with h | h
  · have hq : floorAt z (max (d-b) (min u L)) = floorAt z u := by
      refine le_antisymm up (floor_mono z ?_)
      rw [min_eq_left h]
      exact le_max_right _ _
    rw [hq]
  · rw [filled hr hb.2 (h.trans (floor_ge _ _))]
    exact (filled hr hb.2 ((show L ≤ max (d-b) (min u L) by
      rw [min_eq_right h]
      exact le_max_right _ _).trans (floor_ge _ _))).symm

lemma real_buy (p : Data) (a : Rule) (z : Bool) (hi : i < p.n) :
    buy p a z i ≤ plan p a z (state p a z i).2 i ∧
    (state p a z (i+1)).1 =
      min p.B ((state p a z i).1 - debit (p.r i) (p.d i - buy p a z i)) := by
  rw [next_level]
  exact trimmed (u := target p a (state p a z i).2 i) (d := p.d i) z
    (p.eff i hi) (level_in_range p a z hi.le) (no_shortage p a z hi)

lemma online_feasible (p : Data) (a : Rule) (z : Bool) :
    Feasible p z (buy p a z) (fun i => (state p a z i).1) := by
  refine ⟨rfl, fun i hi => level_in_range p a z hi, fun i hi => ⟨?_,?_⟩⟩
  · rintro rfl
    exact floor_nonneg _
  · exact (real_buy p a z hi).2.trans_le (min_le_right _ _)

end Shaving
