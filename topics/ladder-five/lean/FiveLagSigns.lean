import FiveLags
import FiveBlocks
import FivePropagate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace Five.Packed

open Ladder

/-- One step of the ordered pair of successive scaled lag weights. -/
def bStep (u v rc sc : Code) (k d : ℕ) (p : Code × Code) (j : ℕ) : Code × Code :=
  if h : j < 210 then
    (p.2, C 16 ^ (j+1) * blocks u v 6 (d*(j+1)) (coeff k ⟨j,h⟩) +
      rc * p.2 + C 16 * sc * p.1)
  else p

/-- The second coordinate evaluates to the lag scaled by `16^j * z^(d*j)`. -/
def bCode (u v rc sc : Code) (k d : ℕ) : ℕ → Code × Code
  | 0 => (C 0, C (-1))
  | j+1 => bStep u v rc sc k d (bCode u v rc sc k d j) j

private def checkFrom (u v rc sc : Code) (k d w : ℕ) : ℕ → (Code × Code) → ℕ → Bool
  | 0, _, _ => true
  | len+1, p, j =>
    let q := bStep u v rc sc k d p j
    pos w (d*(j+1)+1) q.2 && checkFrom u v rc sc k d w len q (j+1)

/-- Test a segment of lag weights with a single cached pass through the recurrence. -/
def checkB (u v rc sc : Code) (k d w start len : ℕ) : Bool :=
  checkFrom u v rc sc k d w len (bCode u v rc sc k d start) start

theorem checkB_pos (u v rc sc : Code) (k d w start len j : ℕ)
    (h : checkB u v rc sc k d w start len) (hlo : start < j) (hhi : j ≤ start+len) :
    pos w (d*j+1) (bCode u v rc sc k d j).2 := by
  induction len generalizing start with
  | zero => omega
  | succ len ih =>
    change (pos w (d*(start+1)+1) (bCode u v rc sc k d (start+1)).2 &&
      checkB u v rc sc k d w (start+1) len) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    by_cases he : j = start+1
    · rwa [he]
    · exact ih (start+1) hb (by omega) (by omega)

private theorem repBPair {w k d : ℕ} {y x z r s : ℝ} {u v rc sc : Code}
    (hu : Rep w y u (x*z)) (hv : Rep w y v z)
    (hr : Rep w y rc (16*r*z^d)) (hs : Rep w y sc (16*s*z^(2*d)))
    (hlen : ∀ i : Fin 210, (coeff k i).length ≤ d*(i.val+1)+1)
    (j : ℕ) (hj : j ≤ 210) :
    let b := lagB (fun i => ev x (coeff k i)) r s
    Rep w y (bCode u v rc sc k d j).1
      (if j = 0 then 0 else (16:ℝ)^(j-1) * z^(d*(j-1)) * b (j-1)) ∧
    Rep w y (bCode u v rc sc k d j).2 ((16:ℝ)^j * z^(d*j) * b j) := by
  let b := lagB (fun i => ev x (coeff k i)) r s
  induction j with
  | zero =>
    exact ⟨by simpa [bCode] using repC w y 0,
      by simpa [bCode, lagB_zero] using repC w y (-1)⟩
  | succ j ih =>
    have hj' : j < 210 := by omega
    obtain ⟨hp, hq⟩ := ih (by omega)
    change Rep w y (bCode u v rc sc k d (j+1)).1
        (if j+1 = 0 then 0 else (16:ℝ)^(j+1-1) * z^(d*(j+1-1)) * b (j+1-1)) ∧
      Rep w y (bCode u v rc sc k d (j+1)).2 ((16:ℝ)^(j+1) * z^(d*(j+1)) * b (j+1))
    simp only [bCode, bStep, dif_pos hj', Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    refine ⟨hq, ?_⟩
    have ha := ((repC w y 16).pow (j+1)).mul (repBlocks hu hv 6 _ _ (hlen ⟨j,hj'⟩))
    have H := (ha.add (hr.mul hq)).add (((repC w y 16).mul hs).mul hp)
    convert H using 1
    cases j with
    | zero =>
      simp only [b, lagB_zero, lagB_one, if_true, pow_zero, pow_one, mul_zero,
        zero_add, mul_one, one_mul, Int.cast_ofNat, show (⟨0, hj'⟩ : Fin 210) = 0 from rfl]
      ring
    | succ j =>
      rw [show b (j+1+1) = ev x (coeff k ⟨j+1,hj'⟩) + r*b (j+1) + s*b j from
        lagB_step _ _ _ j hj']
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Int.cast_ofNat]
      rw [show d*(j+1+1) = d*(j+1)+d by ring,
        show d*(j+1) = d*j+d by ring, Nat.mul_comm 2 d, Nat.mul_succ, Nat.mul_one]
      simp only [pow_add, pow_one]
      ring

/-- A verified packed slot certifies the corresponding unscaled weight. -/
theorem lagB_positive {w k d : ℕ} {y x z r s : ℝ} {u v rc sc : Code}
    (hu : Rep (base w) y u (x*z)) (hv : Rep (base w) y v z)
    (hr : Rep (base w) y rc (16*r*z^d)) (hs : Rep (base w) y sc (16*s*z^(2*d)))
    (hlen : ∀ i : Fin 210, (coeff k i).length ≤ d*(i.val+1)+1)
    (hy : 0 ≤ y) (hz : 0 < z) (j : ℕ) (hhi : j ≤ 210)
    (h : pos w (d*j+1) (bCode u v rc sc k d j).2) :
    0 < lagB (fun i => ev x (coeff k i)) r s j := by
  have hp := (repBPair hu hv hr hs hlen j hhi).2.positive hy h
  exact pos_of_mul_pos_right hp (by positivity)

end Five.Packed
