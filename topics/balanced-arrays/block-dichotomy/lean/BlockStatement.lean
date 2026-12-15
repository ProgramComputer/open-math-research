import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Powerset

/-! Each labeled binary column is the set of rows occupied in it. -/
namespace Blocks
open Finset
abbrev Special (n d : ℕ) := Fin d → Finset (Fin n)

def legal {n d rL : ℕ} (r k : ℕ)
    (p : Special n d × Special n rL) : Prop :=
  (∀ j, (p.1 j).card = k) ∧ (∀ j, (p.2 j).card = k) ∧
  (∀ i : Fin n, (univ.filter (fun j => i ∈ p.1 j)).card ≤ r) ∧
  (∀ i j l, i ∈ p.1 j → i ∉ p.2 l)

noncomputable def count (n d r L k : ℕ) : ℕ := by
  classical
  exact Fintype.card {p : Special n d × Special n L // legal r k p}

def used (d r k : ℕ) := (d*k+r-1)/r
def base (n d r k : ℕ) := (n-used d r k).choose k
def top (n d r : ℕ) := n*r/(d+r)

end Blocks
