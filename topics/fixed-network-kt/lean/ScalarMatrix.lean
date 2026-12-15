import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Gossip
noncomputable section

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℝ
abbrev Vec (N : ℕ) := Fin N → ℝ

def J (N : ℕ) : Mat N := Matrix.of fun _ _ => (N:ℝ)⁻¹
variable {N : ℕ}

structure Stoch (W : Mat N) : Prop where
  entry : ∀ i j, 0 ≤ W i j
  row : ∀ i, ∑ j, W i j = 1
  col : ∀ j, ∑ i, W i j = 1

def avg (v : Vec N) : ℝ := (∑ i, v i) / (N : ℝ)

def Close (M : Mat N) : Prop :=
  ∀ i j, |M i j - (N:ℝ)⁻¹| ≤ (1/1024 : ℝ) / N

end
end Gossip
