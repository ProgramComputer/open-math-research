import RmBase
import Mathlib.Data.Fintype.Pi

noncomputable section
namespace Reuse
open scoped Classical
variable {R V T : Type} [Fintype R] [Fintype V] [LinearOrder V] [Fintype T]

namespace RankKit
variable (D : RankKit R)

def eps : ℝ := 1 / (D.K * D.K)
def price (c : V → ℝ) (r : V → R) (v : V) : ℝ := c v * (1 - D.eps * D.g (r v))
def before (c : V → ℝ) (r : V → R) (v u : V) : Prop :=
  D.price c r u < D.price c r v ∨ (D.price c r v = D.price c r u ∧ v < u)
def prob (r : V → R) : ℝ := ∏ v, D.p (r v)
def av (f : (V → R) → ℝ) : ℝ := ∑ r, D.prob r * f r

def pre (c : V → ℝ) (A : (V → R) → V → T → ℝ) (r : V → R) (u : V) (t : T) : ℝ :=
  ∑ v, if D.before c r v u then A r v t else 0

end RankKit
structure Profile (D : RankKit R) (c : V → ℝ) (z : V → T → ℝ) (A : (V → R) → V → T → ℝ) : Prop where
  cn : ∀ u, 0 ≤ c u
  zn : ∀ u t, 0 ≤ z u t
  an : ∀ r u t, 0 ≤ A r u t
  zsum : ∀ t, ∑ u, z u t ≤ 1
  asum : ∀ r t, ∑ u, A r u t ≤ 1
  stable : ∀ (u : V) (r s : V → R) (v : V) (t : T),
    (∀ w, w ≠ u → r w = s w) → D.before c r v u → D.before c s v u → A r v t = A s v t
  scan : ∀ r v (h : T → ℝ), (∀ t, 0 ≤ h t) →
    ((∀ t, h t ≤ z v t) ∨ (∀ t, h t ≤ D.av (fun s => A s v t))) →
    ∑ t, h t * (1 - D.pre c A r v t) ≤ ∑ t, A r v t

def reward (c : V → ℝ) (z : V → T → ℝ) : ℝ := ∑ u, ∑ t, c u * z u t
end Reuse
