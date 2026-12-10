import KWStatement
import BooleanSpan

namespace Semaev
variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Filtration before level e, including the zero space for e = 0. -/
def Earlier (e : ℕ) (f : Functions ι (ZMod 2)) : Prop :=
  f = 0 ∨ ∃ b < e, f ∈ squarefreeSpan b

/-- A nonzero kernel vector of the homogeneous multiplication map, written
using representatives in the filtered algebra. We only ask about j < 2d,
where the degree-j part of the trivial syzygy module is zero. -/
def EarlyFall (d : ℕ) (s : Fin n → Functions ι (ZMod 2)) (j : ℕ) : Prop :=
  d ≤ j ∧ j < 2*d ∧
  ∃ g : Fin n → Functions ι (ZMod 2),
    (∀ t, g t ∈ squarefreeSpan (j-d)) ∧
    (∃ t, ¬ Earlier (j-d) (g t)) ∧ Earlier j (∑ t, g t * s t)

def ExactBound : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K] (n m k : ℕ),
    Fintype.card K = 2^n → 3 ≤ m → m ≤ k → k ≤ n →
    n - 1 ≤ m * (k - (m-1)) * (m-1) →
    ∃ ν : Fin k → K, LinearIndependent (ZMod 2) ν ∧
      ∀ (basis : Module.Basis (Fin n) (ZMod 2) K) (a c : K), a ≠ 0 → c ≠ 0 →
        let d := m * (m-1)
        let s := coordinates basis (descended ν a c m)
        (∀ j, s j ∈ squarefreeSpan d) ∧
        IsLeast {j | EarlyFall d s j} (d+1)
end Semaev
