import FreeFinite
import FreeOrbit
import FreeBoundary
namespace Free
open Ladder
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 4000000
variable {x : ℝ} {f : ℕ → ℝ}
theorem b1 (x : ℝ) : ev x B1 = 2*q1 x := by
  have h := checked (u := B1) (v := times 2 Q1) (by decide +kernel) x
  simpa only [ev_times, Int.cast_ofNat, q1] using h
theorem b2 (x : ℝ) : ev x B2 = 25*q2 x + 3*q1 x * ev x B1 := by
  have h := checked (u := B2) (v := add (times 25 Q2) (mul (times 3 Q1) B1)) (by decide +kernel) x
  simpa only [ev_add,ev_times, ev_mul, Int.cast_ofNat, q2, q1] using h
theorem b3 (x : ℝ) : ev x B3 = 125*q3 x + 3*q1 x * ev x B2 := by
  have h := checked (u := B3) (v := add (times 125 Q3) (mul (times 3 Q1) B2)) (by decide +kernel) x
  simpa only [ev_add,ev_times, ev_mul, Int.cast_ofNat, q3, q1] using h
theorem b4 (x : ℝ) : ev x B4 = 625*q4 x + 3*q1 x * ev x B3 := by
  have h := checked (u := B4) (v := add (times 625 Q4) (mul (times 3 Q1) B3)) (by decide +kernel) x
  simpa only [ev_add,ev_times, ev_mul, Int.cast_ofNat, q4, q1] using h
theorem b5 (x : ℝ) : ev x B5 = 3125*q5 x + 3*q1 x * ev x B4 := by
  have h := checked (u := B5) (v := add (times 3125 Q5) (mul (times 3 Q1) B4)) (by decide +kernel) x
  simpa only [ev_add,ev_times, ev_mul, Int.cast_ofNat, q5, q1] using h
theorem b6 (x : ℝ) : ev x B6 = 15625*q6 x + 3*q1 x * ev x B5 := by
  have h := checked (u := B6) (v := add (times 15625 Q6) (mul (times 3 Q1) B5)) (by decide +kernel) x
  simpa only [ev_add,ev_times, ev_mul, Int.cast_ofNat, q6, q1] using h
theorem growth_step (h : Rec x f) (n : ℕ) :
    3125*growth f x (n+20) =
      625*ev x B1*growth f x (n+16) +
      125*ev x B2*growth f x (n+12) +
      25*ev x B3*growth f x (n+8) +
      5*ev x B4*growth f x (n+4) +
      ev x B5*growth f x n +
      ev x B6*det f n := by
  simp only [growth, Nat.add_assoc, Nat.reduceAdd, orbit h n, b6, b5, b4, b3, b2, b1]
  ring

theorem starts (h : Init f x) (hx : 0 < x) (n : ℕ) (hn : n < 10)
    (hb : x ≤ bound (n+1)) : 0 < det f n := by
  interval_cases n
  · rw [dt0 h]
    exact pos_T0 hx (by simpa [bound] using hb)
  · rw [dt1 h]
    exact pos_T1 hx (by simpa [bound] using hb)
  · rw [dt2 h]
    exact pos_T2 hx (by simpa [bound] using hb)
  · rw [dt3 h]
    exact pos_T3 hx (by simpa [bound] using hb)
  · rw [dt4 h]
    exact pos_T4 hx (by simpa [bound] using hb)
  · rw [dt5 h]
    exact pos_T5 hx (by simpa [bound] using hb)
  · rw [dt6 h]
    exact pos_T6 hx (by simpa [bound] using hb)
  · rw [dt7 h]
    exact pos_T7 hx (by simpa [bound] using hb)
  · rw [dt8 h]
    exact pos_T8 hx (by simpa [bound] using hb)
  · rw [dt9 h]
    exact pos_T9 hx (by simpa [bound] using hb)

theorem all_pos (h : Init f x) (hx : 0 < x) (hb : x ≤ 105) (n : ℕ) (lo : 6 ≤ n) :
    0 < det f n ∧ 0 < growth f x n := by
  induction n using Nat.strong_induction_on
  · rename_i n ih
    have hp : 0 < q1 x := by
      have hv := pos_B1 hx hb
      rw [b1] at hv
      exact pos_of_mul_pos_right hv (by norm_num)
    constructor
    · by_cases hsmall : n < 10
      · apply starts h hx n hsmall
        simpa [bound, show ¬ n+1 ≤ 1 by omega, show ¬ n+1 ≤ 3 by omega,
          show ¬ n+1 ≤ 5 by omega, show ¬ n+1 ≤ 6 by omega] using hb
      obtain ⟨m,rfl⟩ : ∃ m, n = m+4 := ⟨n-4,by omega⟩
      obtain ⟨hm, hg⟩ := ih m (by omega) (by omega)
      unfold growth at hg
      exact pos_of_mul_pos_right ((mul_pos (mul_pos (by norm_num : (0:ℝ)<3) hp) hm).trans
        (sub_pos.mp hg)) (by norm_num)
    · by_cases ht : n < 26
      · exact first_growth h hx hb n lo ht
      obtain ⟨m,rfl⟩ : ∃ m, n = m+20 := ⟨n-20,by omega⟩
      apply pos_of_mul_pos_right _ (by norm_num : (0:ℝ) ≤ 3125)
      rw [growth_step h.recu m]
      have e1 := pos_B1 hx hb
      have e2 := pos_B2 hx hb
      have e3 := pos_B3 hx hb
      have e4 := pos_B4 hx hb
      have e5 := pos_B5 hx hb
      have e6 := pos_B6 hx hb
      obtain ⟨d0,g0⟩ := ih m (by omega) (by omega)
      obtain ⟨d4,g4⟩ := ih (m+4) (by omega) (by omega)
      obtain ⟨d8,g8⟩ := ih (m+8) (by omega) (by omega)
      obtain ⟨d12,g12⟩ := ih (m+12) (by omega) (by omega)
      obtain ⟨d16,g16⟩ := ih (m+16) (by omega) (by omega)
      positivity

theorem gap (h : Init f x) (n : ℕ) (hx : 0 < x) (hb : x ≤ bound (n+1)) :
    0 < det f n := by
  by_cases hsmall : n < 10
  · exact starts h hx n hsmall hb
  exact (all_pos h hx (hb.trans (by unfold bound; split_ifs <;> norm_num)) n (by omega)).1
#print axioms gap
end
end Free
