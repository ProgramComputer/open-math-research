import KWExact

namespace Semaev
variable {ι : Type*} [Fintype ι] {n : ℕ}
abbrev Bin (ι : Type*) := Functions ι (ZMod 2)

/-- A coefficient of a generator of degree d contributing to degree e.
Negative degrees have no nonzero representatives. -/
def CoeffAt (d e : ℕ) (p : Bin ι) : Prop :=
  p = 0 ∨ (d ≤ e ∧ p ∈ squarefreeSpan (e-d))

/-- Membership in the trivial syzygy module, modulo lower degree.
The diagonal terms give h_i e_i. An entry B_ij gives h_j e_i + h_i e_j. -/
def TrivialAt (d e : ℕ) (s g : Fin n → Bin ι) : Prop :=
  ∃ (A : Fin n → Bin ι) (B : Fin n → Fin n → Bin ι),
    (∀ i, CoeffAt d e (A i)) ∧ (∀ i j, CoeffAt d e (B i j)) ∧
    ∀ i, Earlier e (g i - (A i * s i + ∑ j, (B i j + B j i) * s j))

/-- Noninjectivity of multiplication after quotient by the trivial syzygies,
using filtered representatives. The family is required separately to have
independent images in degree d, so the exceptional projection case is absent. -/
def Fall (d : ℕ) (s : Fin n → Bin ι) (j : ℕ) : Prop :=
  d ≤ j ∧ ∃ g : Fin n → Bin ι, (∀ i, g i ∈ squarefreeSpan (j-d)) ∧
    ¬ TrivialAt d (j-d) s g ∧ Earlier j (∑ i, g i * s i)

def FirstFall (d : ℕ) (s : Fin n → Bin ι) (j : ℕ) : Prop :=
  (∀ t, s t ∈ squarefreeSpan d) ∧
  (∀ w : Fin n → ZMod 2, Earlier d (∑ t, w t • s t) → ∀ t, w t = 0) ∧
  IsLeast {q | Fall d s q} j

def Attainment : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] [Fintype K] (n m k : ℕ),
    Fintype.card K = 2^n → 3 ≤ m → m ≤ k → k ≤ n →
    n - 1 ≤ m * (k - (m-1)) * (m-1) →
    ∃ ν : Fin k → K, LinearIndependent (ZMod 2) ν ∧
      ∀ (basis : Module.Basis (Fin n) (ZMod 2) K) (a c : K), a ≠ 0 → c ≠ 0 →
        FirstFall (m*(m-1)) (coordinates basis (descended ν a c m)) (m*(m-1)+1)
end Semaev
