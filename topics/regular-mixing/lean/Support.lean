import Counting

noncomputable section
namespace Mixing
open Finset

abbrev Score := Policy → ℕ → ℝ

def Wins (f : Score) (P : Policy → Prop) : Prop :=
  ∃ w g, P w ∧ ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ n : ℕ,
    n*(g-ε)-B ≤ f w n ∧ ∀ v, f v n ≤ n*(g+ε)+B

/-- An upper estimate for any prefix of any policy. -/
def Feas (f : Score) (u v : ℝ) : Prop :=
  ∃ B : ℝ, ∀ w n, f w n ≤ u*X w n + n*v + B

/-- A bound that the mechanical word of frequency t approaches within e per step. -/
def Touch (t : ℝ) (f : Score) (e : ℝ) : Prop :=
  ∃ u v, Feas f u v ∧ ∃ B : ℝ, ∀ n : ℕ, n*(u*t+v-e)-B ≤ f (mech t) n

def Tight (t : ℝ) (f : Score) : Prop :=
  ∀ e : ℝ, 0 < e → Touch t f e

variable {P : Policy → Prop} {f h : Score} {t u v e d : ℝ}

lemma wins_of_sandwich {w : Policy} (hw : P w) {g B C : ℝ}
    (hl : ∀ n : ℕ, n*g-B ≤ f w n)
    (hu : ∀ v n, f v n ≤ n*g+C) : Wins f P := by
  refine ⟨w, g, hw, fun ε hε => ⟨max B C, fun n => ?_⟩⟩
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hε.le
  constructor
  · linarith [hl n, le_max_left B C]
  · intro v
    linarith [hu v n, le_max_right B C]

lemma Wins.of_close (hwin : Wins f P) {B : ℝ}
    (hb : ∀ w n, |f w n - h w n| ≤ B) : Wins h P := by
  obtain ⟨w, g, hw, hfg⟩ := hwin
  refine ⟨w, g, hw, fun ε hε => ?_⟩
  obtain ⟨C, hc⟩ := hfg ε hε
  refine ⟨B+C, fun n => ?_⟩
  constructor
  · linarith [(hc n).1, (abs_le.mp (hb w n)).2]
  · intro v
    linarith [(hc n).2 v, (abs_le.mp (hb v n)).1]

lemma Touch.add (hf : Touch t f e) (hh : Touch t h d) :
    Touch t (fun w n => f w n + h w n) (e+d) := by
  obtain ⟨u, v, ⟨B, hu⟩, C, hl⟩ := hf
  obtain ⟨s, r, ⟨B', hu'⟩, C', hl'⟩ := hh
  refine ⟨u+s, v+r, ⟨B+B', fun w n => ?_⟩, C+C', fun n => ?_⟩
  · linarith [hu w n, hu' w n]
  · linarith [hl n, hl' n]

lemma Touch.scale (hf : Touch t f e) {c : ℝ} (hc : 0 ≤ c) :
    Touch t (fun w n => c*f w n) (c*e) := by
  obtain ⟨u, v, ⟨B, hu⟩, C, hl⟩ := hf
  refine ⟨c*u, c*v, ⟨c*B, fun w n => ?_⟩, c*C, fun n => ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (hu w n) hc]
  · linarith [mul_le_mul_of_nonneg_left (hl n) hc]

lemma Touch.of_close (hf : Touch t f e) {B : ℝ}
    (hb : ∀ w n, |f w n - h w n| ≤ B) : Touch t h e := by
  obtain ⟨u, v, ⟨C, hu⟩, D, hl⟩ := hf
  refine ⟨u, v, ⟨C+B, fun w n => ?_⟩, D+B, fun n => ?_⟩
  · linarith [hu w n, (abs_le.mp (hb w n)).1]
  · linarith [hl n, (abs_le.mp (hb (mech t) n)).2]

lemma Touch.mono (hf : Touch t f e) (hed : e ≤ d) : Touch t f d := by
  obtain ⟨u, v, hu, C, hl⟩ := hf
  refine ⟨u, v, hu, C, fun n => ?_⟩
  linarith [hl n, mul_le_mul_of_nonneg_left hed (Nat.cast_nonneg (α := ℝ) n)]

lemma linear_touch (ht : 0 ≤ t) (ht' : t ≤ 1) (u v : ℝ) :
    Touch t (fun w n => u*X w n + n*v) 0 := by
  refine ⟨u, v, ⟨0, by simp⟩, |u|, fun n => ?_⟩
  have h : |X (mech t) n - n*t| ≤ 1 := (mech_counts ht ht' 0 n).le
  have h' : |u*(X (mech t) n - n*t)| ≤ |u| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  linarith [(abs_le.mp h').1]

lemma tail_touch (hf : ∀ w n, |f w n| ≤ n*e) (t : ℝ) : Touch t f (2*e) := by
  refine ⟨0, e, ⟨0, fun w n => ?_⟩, 0, fun n => ?_⟩
  · linarith [(abs_le.mp (hf w n)).2]
  · linarith [(abs_le.mp (hf (mech t) n)).1]

end Mixing
end
