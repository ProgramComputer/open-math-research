import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar instance of the steady problem (1) and the horizon problem (23).
The predicted output is eliminated by its defining equality. -/
namespace Economic
noncomputable section
open Finset

def z (x : ℝ) := x * (x-1)
def peak (a x : ℝ) := x + z x ^ 2 * (a * (z x-3) - 1/6)
def flat (a x : ℝ) := x + z x ^ 4 * (a * (2*z x-5) - 1/48)
def cost (y u : ℝ) := (u-1)^2 + y - u
def value (p : ℝ → ℝ) (x : ℝ) := cost (p x) x
def f (_x u : ℝ) := u
def model (x : ℝ) := x
def g (_y _u : ℝ) : ℝ := -1

structure Data where
  w : ℝ
  d : ℝ
  m : ℝ
  v : ℝ
  L : ℝ

structure Plan where
  x : ℕ → ℝ
  u : ℕ → ℝ
  lam : ℕ → ℝ

def out (b : Data) (x u : ℝ) := model x + b.d + b.m*(u-b.v)

def Feasible (b : Data) (N : ℕ) (p : Plan) : Prop :=
  p.x 0 = b.w ∧ ∀ i < N, p.x (i+1) = f (p.x i) (p.u i) ∧
    g (out b (p.x i) (p.u i)) (p.u i) ≤ 0

def objective (b : Data) (N : ℕ) (p : Plan) :=
  (∑ i ∈ range N, cost (out b (p.x i) (p.u i)) (p.u i)) + b.L * p.x N

def Optimal (b : Data) (N : ℕ) (p : Plan) : Prop :=
  Feasible b N p ∧ ∀ r, Feasible b N r → objective b N p ≤ objective b N r

end
end Economic
