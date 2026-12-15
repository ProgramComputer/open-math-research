import ScalarKT
import ScalarRadius

/-! Independent statement of the fixed-network scalar question. Round indices
are zero-based. The feedback c is the negative of the local subgradient. -/
namespace Gossip
open scoped Matrix
noncomputable section
variable {N : ℕ}

abbrev Stream (N : ℕ) := ℕ → Fin N → ℝ → ℝ
abbrev Feedback (N : ℕ) := ℕ → Vec N

def state (M : Mat N) (c : Feedback N) : ℕ → Vec N
  | 0 => 0
  | t+1 => M *ᵥ (state M c t + c t)

def play (M : Mat N) (e : ℝ) (c : Feedback N) (t : ℕ) (i : Fin N) : ℝ :=
  e * h t (state M c t i)

def Legal (M : Mat N) (e : ℝ) (l : Stream N) (c : Feedback N) : Prop :=
  ∀ t i, ConvexOn ℝ Set.univ (l t i) ∧
    (∀ x y, |l t i x - l t i y| ≤ |x - y|) ∧
    ∀ y, l t i (play M e c t i) - c t i * (y - play M e c t i) ≤ l t i y

def cost (l : Fin N → ℝ → ℝ) (x : Vec N) (u : ℝ) : ℝ :=
  avg (fun i => avg (fun j => l j (x i) - l j u))

def regret (M : Mat N) (e u : ℝ) (l : Stream N) (c : Feedback N) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, cost (l t) (play M e c t) u

/-- Uniform sublinear worst-case network regret. Zero loss is allowed. -/
def FixedNetworkQuestion : Prop :=
  ∀ (N : ℕ) [NeZero N] (W : Mat N), Stoch W → Stable W →
    ∃ q : ℕ, 1 ≤ q ∧ ∀ e u : ℝ, 0 < e → ∀ δ : ℝ, 0 < δ →
      ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ l c, Legal (W^q) e l c →
        regret (W^q) e u l c T ≤ δ * T

end
end Gossip
