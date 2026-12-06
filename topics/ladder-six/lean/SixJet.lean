import SixState
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Six
open Polynomial

/-- Value, first derivative and second derivative at `-33/5`, scaled to integers. -/
abbrev Jet := ℤ × ℤ × ℤ

def jadd (a b : Jet) : Jet := (a.1+b.1, a.2.1+b.2.1, a.2.2+b.2.2)
def scale5 (a : Jet) : Jet := (5*a.1, 5*a.2.1, 5*a.2.2)
/-- Product rule for multiplication by `X`, with one extra factor of five. -/
def timesX (a : Jet) : Jet := (-33*a.1, 5*a.1-33*a.2.1, 10*a.2.1-33*a.2.2)
def jaccept (s : ℕ) (f : State → Jet) (u : State) : Jet :=
  if u.cap s then f u else (0,0,0)
def jbridge (s : ℕ) (f : State → Jet) (u : State) : Jet :=
  jadd (f u) (jaccept s f u.link)
def jmove (s : ℕ) (f : State → Jet) (u : State) : Jet :=
  jadd ((if (u.slide false).2 = 0 then scale5 else timesX) (f (u.slide false).1))
       (scale5 (jaccept s f (u.slide true).1))
def jtransfer (s : ℕ) (f : State → Jet) (u : State) : Jet :=
  jmove s (fun v => jmove s (fun w => jbridge s f w.flip) v.flip) u
def jfinish (u : State) : Jet :=
  match u.finish with
  | 0 => (25,0,0)
  | 1 => (-165,25,0)
  | _ => (1089,-330,50)
def jfuture (s : ℕ) : ℕ → State → Jet
  | 0, u => jfinish u
  | n+1, u => jtransfer s (jfuture s n) u

noncomputable section
def x : ℝ := -33/5

def Check (a : Jet) (r : ℝ) (p : Poly) : Prop :=
  (a.1 : ℝ) = r * p.eval x ∧
  (a.2.1 : ℝ) = r * p.derivative.eval x ∧
  (a.2.2 : ℝ) = r * p.derivative.derivative.eval x

theorem check_zero (r : ℝ) : Check (0,0,0) r 0 := by simp [Check]

theorem check_add {a b : Jet} {r : ℝ} {p q : Poly}
    (ha : Check a r p) (hb : Check b r q) : Check (jadd a b) r (p+q) := by
  rcases ha with ⟨ha0,ha1,ha2⟩
  rcases hb with ⟨hb0,hb1,hb2⟩
  simp [Check, jadd, ha0,ha1,ha2,hb0,hb1,hb2, mul_add]

theorem check_scale5 {a : Jet} {r : ℝ} {p : Poly}
    (ha : Check a r p) : Check (scale5 a) (5*r) p := by
  rcases ha with ⟨ha0,ha1,ha2⟩
  simp [Check, scale5, ha0,ha1,ha2, mul_assoc]

theorem check_timesX {a : Jet} {r : ℝ} {p : Poly}
    (ha : Check a r p) : Check (timesX a) (5*r) (X*p) := by
  rcases ha with ⟨ha0,ha1,ha2⟩
  simp only [Check, timesX, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_neg,
    ha0,ha1,ha2, eval_mul, eval_X, derivative_mul, derivative_X, one_mul,
    derivative_add, eval_add]
  unfold x
  constructor
  · ring
  constructor <;> ring

theorem check_accept {s : ℕ} {f : State → Jet} {g : State → Poly} {r : ℝ}
    (h : ∀ u, Check (f u) r (g u)) (u : State) :
    Check (jaccept s f u) r (accept s g u) := by
  simp only [jaccept, accept]
  split
  · exact h u
  · exact check_zero r

theorem check_bridge {s : ℕ} {f : State → Jet} {g : State → Poly} {r : ℝ}
    (h : ∀ u, Check (f u) r (g u)) (u : State) :
    Check (jbridge s f u) r (bridge s g u) :=
  check_add (h u) (check_accept h u.link)

theorem slideExp (u : State) : (u.slide false).2 = 0 ∨ (u.slide false).2 = 1 := by
  cases u with
  | split a b => by_cases ha : a = 0 <;> simp [State.slide, ha]
  | joint k => simp [State.slide]

theorem check_move {s : ℕ} {f : State → Jet} {g : State → Poly} {r : ℝ}
    (h : ∀ u, Check (f u) r (g u)) (u : State) :
    Check (jmove s f u) (5*r) (move s g u) := by
  unfold jmove move
  apply check_add _ (check_scale5 (check_accept h _))
  rcases slideExp u with he|he
  · simpa [he] using check_scale5 (h (u.slide false).1)
  · simpa [he] using check_timesX (h (u.slide false).1)

theorem check_transfer {s : ℕ} {f : State → Jet} {g : State → Poly} {r : ℝ}
    (h : ∀ u, Check (f u) r (g u)) (u : State) :
    Check (jtransfer s f u) (5*(5*r)) (transfer s g u) :=
  check_move (fun v => check_move (fun w => check_bridge h w.flip) v.flip) u

theorem check_finish (u : State) : Check (jfinish u) 25 (X^u.finish) := by
  cases u with
  | joint k => norm_num [Check, jfinish, State.finish, x]
  | split a b =>
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      norm_num [Check, jfinish, State.finish, ha, hb, x, derivative_pow]

def factor : ℕ → ℝ
  | 0 => 25
  | n+1 => 5*(5*factor n)

theorem check_future (s n : ℕ) (u : State) :
    Check (jfuture s n u) (factor n) (future s n u) := by
  induction n generalizing u with
  | zero => exact check_finish u
  | succ n ih => exact check_transfer ih u

def lag (a : Jet) : ℤ := a.2.1^2 - a.1*a.2.2

theorem negative_of_jet (s n : ℕ)
    (h : lag (jbridge s (jfuture s n) (.split 0 0)) < 0) :
    let p := output s (n+1)
    (p.derivative.eval x)^2 - p.eval x * p.derivative.derivative.eval x < 0 := by
  let a := jbridge s (jfuture s n) (.split 0 0)
  let p := output s (n+1)
  change lag a < 0 at h
  change (p.derivative.eval x)^2 - p.eval x * p.derivative.derivative.eval x < 0
  have hc : Check a (factor n) p := check_bridge (check_future s n) (.split 0 0)
  rcases hc with ⟨h0,h1,h2⟩
  have hd : (lag a : ℝ) = (factor n)^2 *
      ((p.derivative.eval x)^2 - p.eval x * p.derivative.derivative.eval x) := by
    simp only [lag, Int.cast_sub, Int.cast_pow, Int.cast_mul, h0,h1,h2]
    ring
  have hh : (lag a : ℝ) < 0 := by exact_mod_cast h
  rw [hd] at hh
  exact neg_of_mul_neg_right hh (sq_nonneg (factor n))
end
end Six
