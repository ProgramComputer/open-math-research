import LadderData
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Ladder
abbrev Co := List ℤ
noncomputable def ev (x : ℝ) : Co → ℝ
  | [] => 0
  | a :: u => a + x * ev x u

def add : Co → Co → Co
  | [], v => v
  | u, [] => u
  | a::u, b::v => (a+b)::add u v

def opp (u : Co) : Co := u.map (-·)
def times (a : ℤ) (u : Co) : Co := u.map (a*·)
def mul : Co → Co → Co
  | [], _ => []
  | a::u, v => add (times a v) (0::mul u v)

theorem ev_add (x : ℝ) (u v : Co) : ev x (add u v) = ev x u + ev x v := by
  induction u generalizing v with
  | nil => simp [add, ev]
  | cons a u ih =>
    cases v with
    | nil => simp [add, ev]
    | cons b v => simp only [add, ev, ih, Int.cast_add]; ring

theorem ev_opp (x : ℝ) (u : Co) : ev x (opp u) = -ev x u := by
  unfold opp
  induction u with
  | nil => simp [ev]
  | cons a u ih => simp only [List.map_cons, ev, ih, Int.cast_neg]; ring

theorem ev_times (x : ℝ) (a : ℤ) (u : Co) : ev x (times a u) = a * ev x u := by
  unfold times
  induction u with
  | nil => simp [ev]
  | cons b u ih => simp only [List.map_cons, ev, ih, Int.cast_mul]; ring

theorem ev_mul (x : ℝ) (u v : Co) : ev x (mul u v) = ev x u * ev x v := by
  induction u with
  | nil => simp [mul, ev]
  | cons a u ih => simp only [mul, ev_add, ev_times, ev, ih, Int.cast_zero]; ring

def zeros (u : Co) := u.all (· == 0)
theorem checked {u v : Co} (h : zeros (add u (opp v)) = true) (x : ℝ) :
    ev x u = ev x v := by
  suffices hh : ∀ a : Co, zeros a = true → ev x a = 0 by
    have e := hh _ h
    rw [ev_add, ev_opp] at e
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using e)
  intro a
  induction a with
  | nil => simp [ev]
  | cons b a ih =>
    simp only [zeros, List.all_cons, Bool.and_eq_true, beq_iff_eq] at *
    rintro ⟨rfl,ha⟩
    simp [ev, ih ha]

def nn (u : Co) := u.all (fun a => decide (0 ≤ a))
def nz (u : Co) := u.any (fun a => decide (0 < a))
theorem ev_nn {x : ℝ} (hx : 0 < x) {u : Co} (h : nn u = true) : 0 ≤ ev x u := by
  induction u with
  | nil => simp [ev]
  | cons a u ih =>
    simp only [nn, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact add_nonneg (Int.cast_nonneg.mpr h.1) (mul_nonneg hx.le (ih h.2))

theorem ev_pos {x : ℝ} (hx : 0 < x) {u : Co} (h : nn u = true) (g : nz u = true) :
    0 < ev x u := by
  induction u with
  | nil => simp [nz] at g
  | cons a u ih =>
    simp only [nn, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [nz, List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at g
    rcases g with g|g
    · exact add_pos_of_pos_of_nonneg (Int.cast_pos.mpr g) (mul_nonneg hx.le (ev_nn hx h.2))
    · exact add_pos_of_nonneg_of_pos (Int.cast_nonneg.mpr h.1) (mul_pos hx (ih h.2 g))

theorem bounded_pos {x : ℝ} {B : ℤ} (hx : 0 < x) (hb : x ≤ B) {u v : Co}
    (hu : nn u = true) (gu : nz u = true) (hv : nn v = true) :
    0 < ev x u + ((B:ℝ)-x)*ev x v :=
  add_pos_of_pos_of_nonneg (ev_pos hx hu gu) (mul_nonneg (sub_nonneg.mpr hb) (ev_nn hx hv))
end Ladder
