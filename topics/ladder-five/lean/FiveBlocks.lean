import FiveEval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace Five.Packed
open Ladder

/-- Split a homogeneous evaluation into two smaller evaluations. The depth
bound affects the cost of the kernel reduction only. -/
def blocks (u v : Code) : ℕ → ℕ → Co → Code
  | 0, d, p => hom u v d p
  | m+1, d, p =>
    if d < 16 then hom u v d p else
      let j := d / 2
      blocks u v m (j-1) (p.take j) * v^(d-(j-1)) +
        u^j * blocks u v m (d-j) (p.drop j)

private theorem split_ev (x : ℝ) (p : Co) (j : ℕ) :
    ev x p = ev x (p.take j) + x^j * ev x (p.drop j) := by
  induction j generalizing p with
  | zero => simp [ev]
  | succ j ih =>
    cases p with
    | nil => simp [ev]
    | cons a p =>
      rw [List.take_succ_cons,List.drop_succ_cons,ev,ev, pow_succ]
      rw [ih p]
      ring

theorem repBlocks {w : ℕ} {x y z : ℝ} {u v : Code}
    (hu : Rep w y u (x*z)) (hv : Rep w y v z) (m d : ℕ) (p : Co)
    (h : p.length ≤ d+1) :
    Rep w y (blocks u v m d p) (ev x p*z^d) := by
  induction m generalizing d p with
  | zero => exact repHom hu hv d p h
  | succ m ih =>
    rw [blocks]
    split
    · exact repHom hu hv d p h
    · let j := d/2
      have hj : 0 < j ∧ j ≤ d := by unfold j; omega
      have a := ih (j-1) (p.take j) (by rw [List.length_take]; omega)
      have b := ih (d-j) (p.drop j) (by rw [List.length_drop]; omega)
      convert (a.mul (hv.pow (d-(j-1)))).add ((hu.pow j).mul b) using 1
      rw [split_ev x p j, add_mul, mul_assoc (ev x (p.take j)), ← pow_add,
        Nat.add_sub_of_le (by omega : j-1 ≤ d), mul_pow]
      have e : z^j * z^(d-j) = z^d := by rw [← pow_add,Nat.add_sub_of_le hj.2]
      linear_combination -(x^j * ev x (p.drop j)) * e
end Five.Packed
