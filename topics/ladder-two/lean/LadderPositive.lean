import LadderOrbit
import LadderFinite
import LadderBoundary
import Mathlib.Tactic.IntervalCases
open Polynomial
namespace Ladder
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
noncomputable section


theorem initial_act (x : ℝ) (f : ℕ → ℝ) (n : ℕ) : act v0 x f n = det f n := by
  simp [act, v0, ev, minor, det]
  ring

theorem final_act (x : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    act v15 x f n = ev x b14 * det f n := by
  change act (⟨b14, [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩ : Vec) x f n = _
  simp only [act, ev, zero_mul, add_zero, minor, det, Nat.add_zero]
  ring

theorem growth_act {x : ℝ} {f : ℕ → ℝ} (h : Rec x f) (n : ℕ) :
    act v1 x f n = growth f x n := by
  have e := shift0 h n
  rw [initial_act, initial_act] at e
  exact (eq_sub_of_add_eq e.symm : act v1 x f n = det f (n+2) - ev x b0 * det f n)

theorem growth_step {x : ℝ} {f : ℕ → ℝ} (h : Rec x f) (hx : 0 < x) (n : ℕ)
    (hd : 0 < det f n) (he : ∀ i, i ≤ 27 → 0 < growth f x (n+i)) :
    0 < growth f x (n+28) := by
  have hp (i : ℕ) (hi : i ≤ 27) : 0 < act v1 x f (n+i) := by
    rw [growth_act h]
    exact he i hi
  rw [← growth_act h]

  rw [shift1 h (n+26)]
  refine add_pos ?_ (mul_pos (pos0 hx) (hp 26 (by decide)))
  rw [shift2 h (n+24)]
  refine add_pos ?_ (mul_pos (pos1 hx) (hp 24 (by decide)))
  rw [shift3 h (n+22)]
  refine add_pos ?_ (mul_pos (pos2 hx) (hp 22 (by decide)))
  rw [shift4 h (n+20)]
  refine add_pos ?_ (mul_pos (pos3 hx) (hp 20 (by decide)))
  rw [shift5 h (n+18)]
  refine add_pos ?_ (mul_pos (pos4 hx) (hp 18 (by decide)))
  rw [shift6 h (n+16)]
  refine add_pos ?_ (mul_pos (pos5 hx) (hp 16 (by decide)))
  rw [shift7 h (n+14)]
  refine add_pos ?_ (mul_pos (pos6 hx) (hp 14 (by decide)))
  rw [shift8 h (n+12)]
  refine add_pos ?_ (mul_pos (pos7 hx) (hp 12 (by decide)))
  rw [shift9 h (n+10)]
  refine add_pos ?_ (mul_pos (pos8 hx) (hp 10 (by decide)))
  rw [shift10 h (n+8)]
  refine add_pos ?_ (mul_pos (pos9 hx) (hp 8 (by decide)))
  rw [shift11 h (n+6)]
  refine add_pos ?_ (mul_pos (pos10 hx) (hp 6 (by decide)))
  rw [shift12 h (n+4)]
  refine add_pos ?_ (mul_pos (pos11 hx) (hp 4 (by decide)))
  rw [shift13 h (n+2)]
  refine add_pos ?_ (mul_pos (pos12 hx) (hp 2 (by decide)))
  rw [shift14 h (n+0)]
  refine add_pos ?_ (mul_pos (pos13 hx) (hp 0 (by decide)))
  rw [final_act]
  exact mul_pos (pos14 hx) hd

theorem after_seven {W : ℕ → ℝ[X]} (h : Rows W) {x : ℝ} (hx : 0 < x) (hb : x ≤ 100)
    (n : ℕ) (hn : 7 ≤ n) : 0 < det (F W x) n ∧ 0 < growth (F W x) x n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : n ≤ 36
    · interval_cases n

      · exact ⟨gap_pos7 h hx hb, growth_pos7 h hx hb⟩
      · exact ⟨gap_pos8 h hx hb, growth_pos8 h hx hb⟩
      · exact ⟨gap_pos9 h hx hb, growth_pos9 h hx hb⟩
      · exact ⟨gap_pos10 h hx hb, growth_pos10 h hx hb⟩
      · exact ⟨gap_pos11 h hx hb, growth_pos11 h hx hb⟩
      · exact ⟨gap_pos12 h hx hb, growth_pos12 h hx hb⟩
      · exact ⟨gap_pos13 h hx hb, growth_pos13 h hx hb⟩
      · exact ⟨gap_pos14 h hx hb, growth_pos14 h hx hb⟩
      · exact ⟨gap_pos15 h hx hb, growth_pos15 h hx hb⟩
      · exact ⟨gap_pos16 h hx hb, growth_pos16 h hx hb⟩
      · exact ⟨gap_pos17 h hx hb, growth_pos17 h hx hb⟩
      · exact ⟨gap_pos18 h hx hb, growth_pos18 h hx hb⟩
      · exact ⟨gap_pos19 h hx hb, growth_pos19 h hx hb⟩
      · exact ⟨gap_pos20 h hx hb, growth_pos20 h hx hb⟩
      · exact ⟨gap_pos21 h hx hb, growth_pos21 h hx hb⟩
      · exact ⟨gap_pos22 h hx hb, growth_pos22 h hx hb⟩
      · exact ⟨gap_pos23 h hx hb, growth_pos23 h hx hb⟩
      · exact ⟨gap_pos24 h hx hb, growth_pos24 h hx hb⟩
      · exact ⟨gap_pos25 h hx hb, growth_pos25 h hx hb⟩
      · exact ⟨gap_pos26 h hx hb, growth_pos26 h hx hb⟩
      · exact ⟨gap_pos27 h hx hb, growth_pos27 h hx hb⟩
      · exact ⟨gap_pos28 h hx hb, growth_pos28 h hx hb⟩
      · exact ⟨gap_pos29 h hx hb, growth_pos29 h hx hb⟩
      · exact ⟨gap_pos30 h hx hb, growth_pos30 h hx hb⟩
      · exact ⟨gap_pos31 h hx hb, growth_pos31 h hx hb⟩
      · exact ⟨gap_pos32 h hx hb, growth_pos32 h hx hb⟩
      · exact ⟨gap_pos33 h hx hb, growth_pos33 h hx hb⟩
      · exact ⟨gap_pos34 h hx hb, growth_pos34 h hx hb⟩
      · exact ⟨gap_pos35 h hx hb, growth_pos35 h hx hb⟩
      · exact ⟨gap_pos36 h hx hb, growth_pos36 h hx hb⟩
    have hrec : Rec x (F W x) := rec_eval h x
    have inc : 0 < growth (F W x) x n := by
      have eqn : n = n-28+28 := by omega
      rw [eqn]
      apply growth_step hrec hx (n-28) (ih (n-28) (by omega) (by omega)).1
      intro i hi
      exact (ih (n-28+i) (by omega) (by omega)).2
    refine ⟨?_, inc⟩
    have d := (ih (n-2) (by omega) (by omega)).1
    have p := mul_pos (pos0 hx) d
    unfold growth at inc
    change 0 < det (F W x) (n+2) - ev x b0 * det (F W x) n at inc
    have g := (ih (n-2) (by omega) (by omega)).2
    unfold growth at g
    rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at g
    exact lt_trans p (sub_pos.mp g)

theorem gap_positive {W : ℕ → ℝ[X]} (h : Rows W) (n : ℕ) (x : ℝ)
    (hx : 0 < x) (hb : x ≤ bound (n+1)) :
    0 < ((W (n+1)).eval (-x))^2 - (W n).eval (-x)*(W (n+2)).eval (-x) := by
  change 0 < det (F W x) n
  by_cases hs : n ≤ 6
  · interval_cases n
    · exact gap_pos0 h hx (by simpa [bound] using hb)
    · exact gap_pos1 h hx (by simpa [bound] using hb)
    · exact gap_pos2 h hx (by simpa [bound] using hb)
    · exact gap_pos3 h hx (by simpa [bound] using hb)
    · exact gap_pos4 h hx (by simpa [bound] using hb)
    · exact gap_pos5 h hx (by simpa [bound] using hb)
    · exact gap_pos6 h hx (by simpa [bound] using hb)
  have h100 : x ≤ 100 := hb.trans (by unfold bound; split_ifs <;> norm_num)
  exact (after_seven h hx h100 n (by omega)).1

#print axioms gap_positive
end
end Ladder
