import GainPlant
import Mathlib.Topology.MetricSpace.Isometry

/-! Statement of the tracking theorem, independent of the proof.
We use W as the invariant domain and E for ambient exosystem estimates.
No projection is needed when E = W and ι is the identity. -/
namespace Gain
noncomputable section
variable {P W E : Type} [MetricSpace P] [MetricSpace W] [MetricSpace E]

def nearest (ι : W → E) (w : W) (z : E) : Prop :=
  ∀ v : W, dist (ι w) z ≤ dist (ι v) z

def error (ι : W → E) (x : P × W) (z : P × E) : ℝ :=
  sqGap (x.1, ι x.2) z

/-- Every nearest point and every minimizing plan is allowed. The observer
continues to use its raw estimate. The scalar η t denotes the noise norm.
Horizon n t + 1 may change at each time. -/
def Tracking : Prop :=
  ∀ {P W U Y E : Type} [MetricSpace P] [MetricSpace W] [MetricSpace U]
    [MetricSpace Y] [MetricSpace E] [Nonempty W] [CompactSpace W]
    [Nonempty U] [CompactSpace U] (A : Plant P W U Y)
    (ι : W → E), Isometry ι → ∀ R : Observer,
    (∀ z : E, ∃ w : W, nearest ι w z) ∧
    (∀ j x, ∃ u, minimizes A.step A.loss j x u) ∧
    ∃ (N : ℕ) (C G : ℝ), 0 < C ∧ 0 < G ∧
    ∀ (n : ℕ → ℕ) (x : ℕ → P × W) (z : ℕ → P × E)
      (w : ℕ → W) (u : ℕ → ℕ → U) (η O : ℕ → ℝ),
    (∀ t, N ≤ n t) →
    (∀ t, nearest ι (w t) (z t).2) →
    (∀ t, minimizes A.step A.loss (n t+1) ((z t).1, w t) (u t)) →
    (∀ t, x (t+1) = A.step (x t) (u t 0)) →
    (∀ t, R.l * error ι (x t) (z t) ≤ O t) →
    (∀ t, O t ≤ R.h * error ι (x t) (z t)) →
    (∀ t, O (t+1) ≤ R.ρ * O t + R.g * η t ^ 2) →
    ∀ K : ℕ, (∑ t ∈ Finset.range (K+1), (A.residual (x t) + error ι (x t) (z t))) ≤
      C * (A.residual (x 0) + error ι (x 0) (z 0)) +
        G * ∑ t ∈ Finset.range (K+1), η t ^ 2

end
end Gain
