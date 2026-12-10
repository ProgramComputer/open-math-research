import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Corner
import Polar
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Module.Submodule.Basic

namespace Semaev
noncomputable section
variable {K : Type*} [Field K] {m n k : ℕ}

abbrev Input (m k : ℕ) := Fin m × Fin k
abbrev Functions (ι K : Type*) := (ι → ZMod 2) → K

def block (ν : Fin k → K) (b : Fin m) : Input m k → K :=
  fun i => if i.1 = b then ν i.2 else 0

def monomial (ν : Fin k → K) (c : K) (m : ℕ) : Test m (Functions (Input m k) K) :=
  fun e j => c ^ j • (∏ b : Fin m, lin (block ν b) ^ e b)

def descended (ν : Fin k → K) (a c : K) (m : ℕ) : Functions (Input m k) K :=
  fold a m (monomial ν c m)

variable [Algebra (ZMod 2) K]

def coordinates {ι : Type*} (basis : Module.Basis (Fin n) (ZMod 2) K)
    (f : Functions ι K) (j : Fin n) : Functions ι (ZMod 2) :=
  fun x => basis.repr (f x) j

/-- Definitions 2.1 and 2.2 in the first two possible degrees, for an independent
family of leading forms of degree d ≥ 2. At multiplier degree one the trivial
syzygies, generated in degree d, have zero component. -/
def FirstFallNext {ι : Type*} [Fintype ι] (d : ℕ) (s : Fin n → Functions ι (ZMod 2)) : Prop :=
  2 ≤ d ∧
  (∀ j, LeDeg d (s j)) ∧
  (∀ w : Fin n → ZMod 2, LeDeg (d-1) (∑ j, w j • s j) → ∀ j, w j = 0) ∧
  ∃ u : Fin n → ι → ZMod 2, (∃ j i, u j i ≠ 0) ∧ LeDeg d (∑ j, lin (u j) * s j)

def Sharpness : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K] (n m k : ℕ),
    Fintype.card K = 2^n → 3 ≤ m → m ≤ k → k ≤ n →
    n - 1 ≤ m * (k - (m-1)) * (m-1) →
    ∃ ν : Fin k → K, LinearIndependent (ZMod 2) ν ∧
      ∀ (basis : Module.Basis (Fin n) (ZMod 2) K) (a c : K), a ≠ 0 → c ≠ 0 →
        FirstFallNext (m * (m-1)) (coordinates basis (descended ν a c m))
end
end Semaev
