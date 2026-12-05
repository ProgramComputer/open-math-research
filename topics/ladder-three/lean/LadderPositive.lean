import LadderOrbit
import LadderFinite
import LadderBoundary
import Mathlib.Tactic.IntervalCases
open Polynomial
namespace Ladder
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
noncomputable section


theorem initial_act (x : ℝ) (f : ℕ → ℝ) (n : ℕ) : act v0 x f n = det f n := by
  simp [act, v0, ev, minor, det]
  ring

theorem final_act (x : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    act v45 x f n = ev x b45 * det f n + ev x b44 * act v1 x f n := by
  rw [act_same lastOrbit, act_sum, act_sum, initial_act]
  have hz : act emptyVec x f n = 0 := by simp [act, emptyVec, ev]
  rw [hz, zero_add]

theorem growth_act {x : ℝ} {f : ℕ → ℝ} (h : Rec x f) (n : ℕ) :
    act v2 x f n = growth f x n := by
  have e := shift0 h (n+1)
  rw [initial_act, initial_act, shift1 h n, initial_act] at e
  unfold growth
  rw [show det f (n+2) = _ from e]
  ring

theorem prior_act {x : ℝ} {f : ℕ → ℝ} (h : Rec x f) (hx : 0 < x) (n : ℕ)
    (hd : 0 < det f n) (he : 0 < growth f x n) : 0 < act v1 x f (n+1) := by
  rw [shift1 h n, growth_act h, initial_act]
  exact add_pos he (mul_pos (ev_pos hx (by decide +kernel) (by decide +kernel)) hd)

theorem growth_step {x : ℝ} {f : ℕ → ℝ} (h : Rec x f) (hx : 0 < x) (n : ℕ)
    (hd : 0 < det f n) (hu : 0 < act v1 x f n)
    (he : ∀ i, i ≤ 42 → 0 < growth f x (n+i)) :
    0 < growth f x (n+43) := by
  have hp (i : ℕ) (hi : i ≤ 42) : 0 < act v2 x f (n+i) := by
    rw [growth_act h]
    exact he i hi
  rw [← growth_act h]

  rw [shift2 h (n+42)]
  refine add_pos ?_ (mul_pos (pos1 hx) (hp 42 (by decide)))
  rw [shift3 h (n+41)]
  refine add_pos ?_ (mul_pos (pos2 hx) (hp 41 (by decide)))
  rw [shift4 h (n+40)]
  refine add_pos ?_ (mul_pos (pos3 hx) (hp 40 (by decide)))
  rw [shift5 h (n+39)]
  refine add_pos ?_ (mul_pos (pos4 hx) (hp 39 (by decide)))
  rw [shift6 h (n+38)]
  refine add_pos ?_ (mul_pos (pos5 hx) (hp 38 (by decide)))
  rw [shift7 h (n+37)]
  refine add_pos ?_ (mul_pos (pos6 hx) (hp 37 (by decide)))
  rw [shift8 h (n+36)]
  refine add_pos ?_ (mul_pos (pos7 hx) (hp 36 (by decide)))
  rw [shift9 h (n+35)]
  refine add_pos ?_ (mul_pos (pos8 hx) (hp 35 (by decide)))
  rw [shift10 h (n+34)]
  refine add_pos ?_ (mul_pos (pos9 hx) (hp 34 (by decide)))
  rw [shift11 h (n+33)]
  refine add_pos ?_ (mul_pos (pos10 hx) (hp 33 (by decide)))
  rw [shift12 h (n+32)]
  refine add_pos ?_ (mul_pos (pos11 hx) (hp 32 (by decide)))
  rw [shift13 h (n+31)]
  refine add_pos ?_ (mul_pos (pos12 hx) (hp 31 (by decide)))
  rw [shift14 h (n+30)]
  refine add_pos ?_ (mul_pos (pos13 hx) (hp 30 (by decide)))
  rw [shift15 h (n+29)]
  refine add_pos ?_ (mul_pos (pos14 hx) (hp 29 (by decide)))
  rw [shift16 h (n+28)]
  refine add_pos ?_ (mul_pos (pos15 hx) (hp 28 (by decide)))
  rw [shift17 h (n+27)]
  refine add_pos ?_ (mul_pos (pos16 hx) (hp 27 (by decide)))
  rw [shift18 h (n+26)]
  refine add_pos ?_ (mul_pos (pos17 hx) (hp 26 (by decide)))
  rw [shift19 h (n+25)]
  refine add_pos ?_ (mul_pos (pos18 hx) (hp 25 (by decide)))
  rw [shift20 h (n+24)]
  refine add_pos ?_ (mul_pos (pos19 hx) (hp 24 (by decide)))
  rw [shift21 h (n+23)]
  refine add_pos ?_ (mul_pos (pos20 hx) (hp 23 (by decide)))
  rw [shift22 h (n+22)]
  refine add_pos ?_ (mul_pos (pos21 hx) (hp 22 (by decide)))
  rw [shift23 h (n+21)]
  refine add_pos ?_ (mul_pos (pos22 hx) (hp 21 (by decide)))
  rw [shift24 h (n+20)]
  refine add_pos ?_ (mul_pos (pos23 hx) (hp 20 (by decide)))
  rw [shift25 h (n+19)]
  refine add_pos ?_ (mul_pos (pos24 hx) (hp 19 (by decide)))
  rw [shift26 h (n+18)]
  refine add_pos ?_ (mul_pos (pos25 hx) (hp 18 (by decide)))
  rw [shift27 h (n+17)]
  refine add_pos ?_ (mul_pos (pos26 hx) (hp 17 (by decide)))
  rw [shift28 h (n+16)]
  refine add_pos ?_ (mul_pos (pos27 hx) (hp 16 (by decide)))
  rw [shift29 h (n+15)]
  refine add_pos ?_ (mul_pos (pos28 hx) (hp 15 (by decide)))
  rw [shift30 h (n+14)]
  refine add_pos ?_ (mul_pos (pos29 hx) (hp 14 (by decide)))
  rw [shift31 h (n+13)]
  refine add_pos ?_ (mul_pos (pos30 hx) (hp 13 (by decide)))
  rw [shift32 h (n+12)]
  refine add_pos ?_ (mul_pos (pos31 hx) (hp 12 (by decide)))
  rw [shift33 h (n+11)]
  refine add_pos ?_ (mul_pos (pos32 hx) (hp 11 (by decide)))
  rw [shift34 h (n+10)]
  refine add_pos ?_ (mul_pos (pos33 hx) (hp 10 (by decide)))
  rw [shift35 h (n+9)]
  refine add_pos ?_ (mul_pos (pos34 hx) (hp 9 (by decide)))
  rw [shift36 h (n+8)]
  refine add_pos ?_ (mul_pos (pos35 hx) (hp 8 (by decide)))
  rw [shift37 h (n+7)]
  refine add_pos ?_ (mul_pos (pos36 hx) (hp 7 (by decide)))
  rw [shift38 h (n+6)]
  refine add_pos ?_ (mul_pos (pos37 hx) (hp 6 (by decide)))
  rw [shift39 h (n+5)]
  refine add_pos ?_ (mul_pos (pos38 hx) (hp 5 (by decide)))
  rw [shift40 h (n+4)]
  refine add_pos ?_ (mul_pos (pos39 hx) (hp 4 (by decide)))
  rw [shift41 h (n+3)]
  refine add_pos ?_ (mul_pos (pos40 hx) (hp 3 (by decide)))
  rw [shift42 h (n+2)]
  refine add_pos ?_ (mul_pos (pos41 hx) (hp 2 (by decide)))
  rw [shift43 h (n+1)]
  refine add_pos ?_ (mul_pos (pos42 hx) (hp 1 (by decide)))
  rw [shift44 h (n+0)]
  refine add_pos ?_ (mul_pos (pos43 hx) (hp 0 (by decide)))
  rw [final_act]
  exact add_pos (mul_pos (pos45 hx) hd) (mul_pos (pos44 hx) hu)

theorem after_seven {W : ℕ → ℝ[X]} (h : Rows W) {x : ℝ} (hx : 0 < x) (hb : x ≤ 140)
    (n : ℕ) (hn : 7 ≤ n) : 0 < det (F W x) n ∧ 0 < growth (F W x) x n := by
  induction n using Nat.strong_induction_on
  · rename_i n ih
    by_cases hs : n ≤ 50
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
      · exact ⟨gap_pos37 h hx hb, growth_pos37 h hx hb⟩
      · exact ⟨gap_pos38 h hx hb, growth_pos38 h hx hb⟩
      · exact ⟨gap_pos39 h hx hb, growth_pos39 h hx hb⟩
      · exact ⟨gap_pos40 h hx hb, growth_pos40 h hx hb⟩
      · exact ⟨gap_pos41 h hx hb, growth_pos41 h hx hb⟩
      · exact ⟨gap_pos42 h hx hb, growth_pos42 h hx hb⟩
      · exact ⟨gap_pos43 h hx hb, growth_pos43 h hx hb⟩
      · exact ⟨gap_pos44 h hx hb, growth_pos44 h hx hb⟩
      · exact ⟨gap_pos45 h hx hb, growth_pos45 h hx hb⟩
      · exact ⟨gap_pos46 h hx hb, growth_pos46 h hx hb⟩
      · exact ⟨gap_pos47 h hx hb, growth_pos47 h hx hb⟩
      · exact ⟨gap_pos48 h hx hb, growth_pos48 h hx hb⟩
      · exact ⟨gap_pos49 h hx hb, growth_pos49 h hx hb⟩
      · exact ⟨gap_pos50 h hx hb, growth_pos50 h hx hb⟩
    have hrec : Rec x (F W x) := rec_eval h x
    have u (i : ℕ) (h₁ : 7 ≤ i) (h₂ : i < n) : 0 < act v1 x (F W x) (i+1) :=
      prior_act hrec hx i (ih i h₂ h₁).1 (ih i h₂ h₁).2
    have inc : 0 < growth (F W x) x n := by
      have hu := u (n-44) (by omega) (by omega)
      rw [show n-44+1 = n-43 by omega] at hu
      conv_rhs => rw [show n = n-43+43 by omega]
      apply growth_step hrec hx (n-43) (ih (n-43) (by omega) (by omega)).1 hu
      intro i hi
      exact (ih (n-43+i) (by omega) (by omega)).2
    refine ⟨?_, inc⟩
    have hu := u (n-2) (by omega) (by omega)
    rw [show n-2+1 = n-1 by omega] at hu
    have e := shift0 hrec (n-1)
    rw [initial_act, initial_act, Nat.sub_add_cancel (by omega : 1 ≤ n)] at e
    rw [e]
    exact add_pos hu (mul_pos (ev_pos hx (by decide +kernel) (by decide +kernel))
      (ih (n-1) (by omega) (by omega)).1)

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
  have h140 : x ≤ 140 := hb.trans (by unfold bound; split_ifs <;> norm_num)
  exact (after_seven h hx h140 n (by omega)).1

#print axioms gap_positive
end
end Ladder
