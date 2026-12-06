import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Real.Basic

namespace Six
open Polynomial
inductive State where
  | split (a b : ℕ)
  | joint (k : ℕ)
  deriving DecidableEq, Repr

def State.flip : State → State
  | .split a b => .split b a
  | .joint k => .joint k

def State.cap (s : ℕ) : State → Bool
  | .split a b => decide (a ≤ s ∧ b ≤ s)
  | .joint k => decide (k ≤ s)

def State.finish : State → ℕ
  | .split a b => (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1)
  | .joint _ => 1

def State.slide : State → Bool → State × ℕ
  | .split a b, false => (.split 0 b, if a = 0 then 0 else 1)
  | .split a b, true => (.split (a+1) b, 0)
  | .joint k, false => (.split 0 k, 0)
  | .joint k, true => (.joint (k+1), 0)

def State.link : State → State
  | .split a b => .joint (a+b+1)
  | .joint k => .joint (k+1)

noncomputable section
abbrev Poly := Polynomial ℝ
def accept (s : ℕ) (f : State → Poly) (u : State) : Poly :=
  if u.cap s then f u else 0

def bridge (s : ℕ) (f : State → Poly) (u : State) : Poly :=
  f u + accept s f u.link

def move (s : ℕ) (f : State → Poly) (u : State) : Poly :=
  X ^ (u.slide false).2 * f (u.slide false).1 + accept s f (u.slide true).1

def transfer (s : ℕ) (f : State → Poly) (u : State) : Poly :=
  move s (fun v => move s (fun w => bridge s f w.flip) v.flip) u

def future (s : ℕ) : ℕ → State → Poly
  | 0, u => X ^ u.finish
  | n+1, u => transfer s (future s n) u

def output (s : ℕ) : ℕ → Poly
  | 0 => 1
  | n+1 => bridge s (future s n) (.split 0 0)
end
end Six
