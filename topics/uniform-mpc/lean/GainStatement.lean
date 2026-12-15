import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The state type is the common prediction domain. An element of U is an
admissible control. The distance and noise variables represent squared norms. -/
namespace Gain
structure Model (X U : Type) where
  f : X → U → X
  stage : X → U → ℝ
  sigma : X → ℝ
  dist : X → X → ℝ
  V : ℕ → X → ℝ
  W : X → ℝ
  S : ℝ
  B : ℝ
  a : ℝ
  D : ℝ
  F : ℝ
  hS : 0 < S
  hB : 0 < B
  ha : 0 < a
  hD : 0 < D
  hF : 0 < F
  sn : ∀ x, 0 ≤ sigma x
  dn : ∀ x y, 0 ≤ dist x y
  symm : ∀ x y, dist x y = dist y x
  tri : ∀ x y z, dist x z ≤ 2 * dist x y + 2 * dist y z
  vn : ∀ n x, 0 ≤ V n x
  wn : ∀ x, 0 ≤ W x
  upper : ∀ n x, V n x ≤ S * sigma x
  storage : ∀ x, W x ≤ B * sigma x
  dissip : ∀ x u, W (f x u) - W x ≤ stage x u - a * sigma x
  opt : ∀ n x, ∃ u, V (n+1) x = stage x u + V n (f x u)
  test : ∀ n x u, V (n+1) x ≤ stage x u + V n (f x u)
  step : ∀ x y u, dist (f x u) (f y u) ≤ D * dist x y
  comp : ∀ x y, sigma x ≤ 2 * sigma y + F * dist x y
  perturb : ∀ b : ℝ, 0 < b → ∃ A : ℝ, 0 < A ∧
    ∀ x y u, stage x u ≤ (1+b)*stage y u + A * dist x y

structure Observer where
  l : ℝ
  h : ℝ
  g : ℝ
  ρ : ℝ
  hl : 0 < l
  hh : 0 < h
  hg : 0 < g
  hn : 0 ≤ ρ
  hs : ρ < 1

/-- The controller uses horizon n(t)+1. Constants are chosen before all
sequences including n, so this quantifies over arbitrary horizon changes. -/
def UniformGain : Prop :=
  ∀ {X U : Type} (P : Model X U) (R : Observer),
    ∃ (N : ℕ) (C G : ℝ), 0 < C ∧ 0 < G ∧
    ∀ (n : ℕ → ℕ) (x z : ℕ → X) (u : ℕ → U) (e v O : ℕ → ℝ),
    (∀ t, N ≤ n t) →
    (∀ t, x (t+1) = P.f (x t) (u t)) →
    (∀ t, P.V (n t+1) (z t) = P.stage (z t) (u t) + P.V (n t) (P.f (z t) (u t))) →
    (∀ t, 0 ≤ v t) →
    (∀ t, P.dist (x t) (z t) ≤ e t) →
    (∀ t, R.l * e t ≤ O t) →
    (∀ t, O t ≤ R.h * e t) →
    (∀ t, O (t+1) ≤ R.ρ * O t + R.g * v t) →
    ∀ K : ℕ, (∑ t ∈ Finset.range (K+1), (P.sigma (x t) + e t)) ≤
      C * (P.sigma (x 0) + e 0) + G * ∑ t ∈ Finset.range (K+1), v t

end Gain
