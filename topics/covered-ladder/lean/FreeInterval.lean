import FreeBase
import Mathlib.Tactic.FieldSimp
namespace Free
open Ladder
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def transform (a b : ℤ) : Co → Co × Co
  | [] => ([1], [])
  | c::p =>
    let z := transform a b p
    let w := mul [4,4] z.1
    (w, add (times c w) (mul [b,a] z.2))

theorem transform_eq (a b : ℤ) (x y : ℝ)
    (he : (b:ℝ) + a*y = x*(4+4*y)) (p : Co) :
    0 ≤ y → 0 < ev y (transform a b p).1 ∧
    ev y (transform a b p).2 = ev y (transform a b p).1 * ev x p := by
  intro hy
  induction p with
  | nil => simp [transform, ev]
  | cons c p ih =>
    simp only [transform, ev_mul, ev_add, ev_times]
    have ew : ev y [4,4] = 4+4*y := by simp [ev]; ring
    have eb : ev y [b,a] = x*(4+4*y) := by rw [← he]; simp [ev, mul_comm]
    rw [ew, eb, ih.2]
    refine ⟨mul_pos (by linarith) ih.1, ?_⟩
    rw [ev]
    ring

def test (a b : ℤ) (p : Co) : Bool :=
  let u := (transform a b p).2
  nn u && decide (0 < u.headD 0)

theorem checkedOn {a b : ℤ} {p : Co} (h : test a b p = true) {x : ℝ}
    (ha : (a:ℝ) < 4*x) (hb : 4*x ≤ b) : 0 < ev x p := by
  let y := ((b:ℝ)-4*x)/(4*x-a)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hb) (sub_pos.mpr ha).le
  have he : (b:ℝ) + a*y = x*(4+4*y) := by
    have e : y * (4*x-a) = (b:ℝ)-4*x := div_mul_cancel₀ _ (sub_pos.mpr ha).ne'
    linarith
  have lower (u : Co) (hn : nn u = true) : 0 ≤ ev y u := by
    induction u with
    | nil => simp [ev]
    | cons c u ih =>
      simp only [nn, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hn
      exact add_nonneg (by exact_mod_cast hn.1) (mul_nonneg hy (ih hn.2))
  have top : 0 < ev y (transform a b p).2 := by
    unfold test at h
    cases hu : (transform a b p).2 with
    | nil => simp [hu] at h
    | cons c u =>
      simp [hu, nn] at h
      exact add_pos_of_pos_of_nonneg (Int.cast_pos.mpr h.2) (mul_nonneg hy (lower u (by simpa [nn] using h.1.2)))
  obtain ⟨hw,eq⟩ := transform_eq a b x y he p hy
  rw [eq] at top
  exact pos_of_mul_pos_right top hw.le
end Free
