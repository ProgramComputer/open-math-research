import GainClaim
import GainRequirements

/-! The source uses a compact invariant signal set in (2) and (35), an
ambient observer in (36), and an optimization starting at its estimate in
(38). State both the typed result and the failure for unrestricted extensions. -/
namespace Gain
namespace Example
noncomputable section

def impulse (n : ℕ) (t : ℕ) : ℝ := if t = 0 then -2/(n : ℝ) else 0

def Bound (x z : ℕ → State) (η : ℕ → ℝ) (C G : ℝ) (K : ℕ) : Prop :=
  (∑ t ∈ Finset.range (K+1), (sigma (x t) + err (x t) (z t))) ≤
    C * (sigma (x 0) + err (x 0) (z 0)) + G * ∑ t ∈ Finset.range (K+1), η t ^ 2

/-- Only the noise coefficient must be uniform. C may depend on N. -/
def Uniform : Prop :=
  ∃ (N₀ : ℕ) (G : ℝ), 0 < G ∧ ∀ N : ℕ, N₀ ≤ N → 0 < N →
    ∃ C : ℝ, 0 < C ∧ ∀ x z u η, ClosedLoop N x z u η → ∀ K, Bound x z η C G K

def Obstruction : Prop :=
  ValidData ∧
  (∀ N z, ∃ u, minimizes step loss N z u) ∧
  (∀ (n : ℕ) (η : ℕ → ℝ), ∃ x z u,
    ClosedLoop (n+1) x z u η ∧ x 0 = (0,0) ∧ z 0 = (0,0)) ∧
  (∀ (n : ℕ), 0 < n → ∀ x z u, ClosedLoop (n+1) x z u (impulse n) →
    x 0 = (0,0) → z 0 = (0,0) →
    (z 1).2 ∉ domain ∧ (u 1 0 : ℝ) = 1 ∧ sigma (x 2) = 1 ∧
    ∀ C G, Bound x z (impulse n) C G 2 → (n : ℝ)^2 / 4 ≤ G) ∧
  ¬ Uniform

end
end Example

/-- Controller (38) exactly as written, for estimates in the original
domain of the data. There is no modification of its initial condition. -/
def InDomain : Prop :=
  ∀ {P W U Y : Type} [MetricSpace P] [MetricSpace W] [MetricSpace U]
    [MetricSpace Y] [Nonempty W] [CompactSpace W] [Nonempty U] [CompactSpace U]
    (A : Plant P W U Y) (R : Observer),
    ∃ (N : ℕ) (C G : ℝ), 0 < C ∧ 0 < G ∧
    ∀ (n : ℕ → ℕ) (x z : ℕ → P × W) (u : ℕ → ℕ → U) (η O : ℕ → ℝ),
    (∀ t, N ≤ n t) →
    (∀ t, minimizes A.step A.loss (n t+1) (z t) (u t)) →
    (∀ t, x (t+1) = A.step (x t) (u t 0)) →
    (∀ t, R.l * sqGap (x t) (z t) ≤ O t) →
    (∀ t, O t ≤ R.h * sqGap (x t) (z t)) →
    (∀ t, O (t+1) ≤ R.ρ * O t + R.g * η t ^ 2) →
    ∀ K : ℕ, (∑ t ∈ Finset.range (K+1), (A.residual (x t) + sqGap (x t) (z t))) ≤
      C * (A.residual (x 0) + sqGap (x 0) (z 0)) +
        G * ∑ t ∈ Finset.range (K+1), η t ^ 2

/-- One estimate for all domain-respecting solves, including nearest-point
solves, and an explicit failure with unprojected ambient continuation. -/
def Remark12 : Prop := InDomain ∧ Tracking ∧ Example.Obstruction

end Gain
