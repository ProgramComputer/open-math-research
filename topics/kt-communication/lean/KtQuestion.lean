import KtPotential
import KtLosses

/-! Specification for the potential-based KT instance of the constant
gossip question. The matrix in mix is fixed before the schedule.
The comparator is zero. Uniform sublinear regret would have to hold here. -/
namespace Split

/-- Uniform upper bound over all legal losses and choices of subgradients. -/
def Sublinear (q : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
    ∀ (l : Stream) (g : Feedback), Legal pot q l g → regret pot q l g T ≤ ε*T

/-- A single stream before the schedule, with a cap on just one count.
n is zero-based. The capped communication comes after round n+1. -/
def FiniteBound : Prop :=
  ∀ n B : ℕ, ∃ (l : Stream) (g : Feedback), ∀ q : ℕ → ℕ,
    Legal pot q l g ∧ (q n ≤ B →
      ((1/2 : ℝ)^B * (1/2 : ℝ)^B * (2 : ℝ)^(n+2)) /
        (1024 * ((n:ℝ)+2)^3 * (2*((n:ℝ)+2)+1)) ≤
        regret pot q l g ((n+2)+(n+2)))

def CommunicationQuestion : Prop :=
  MatrixOK ∧ FiniteBound ∧
  (∀ q : ℕ → ℕ, Sublinear q →
    (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → n < 8 * q n) ∧
    (∃ N : ℕ, ∀ T : ℕ, N ≤ T → T^2 ≤ 64 * ∑ i ∈ Finset.range T, q i)) ∧
  ¬ ∃ q : ℕ → ℕ, (∃ B : ℕ, ∀ n, q n ≤ B) ∧ Sublinear q

end Split
