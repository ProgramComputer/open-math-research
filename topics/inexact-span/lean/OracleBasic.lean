import InexactClaim
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A maximum over a truncated simplex

The missing simplex mass acts as a zero affine function. This makes the
maximum nonnegative. For fixed weights the objective is affine in the
query point. Its slope gives an exact subgradient at any maximizing point.
-/

noncomputable section
namespace Inexact

open scoped RealInnerProductSpace

variable {d N : ℕ}

/-- We allow unused mass so that zero weights are feasible. -/
def simplex (N : ℕ) : Set (Fin (N + 1) → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}

theorem zero_mem_simplex (N : ℕ) : 0 ∈ simplex N := by
  simp [simplex]

theorem simplex_le_one {u : Fin (N + 1) → ℝ} (hu : u ∈ simplex N)
    (i : Fin (N + 1)) : u i ≤ 1 :=
  (Finset.single_le_sum (f := u) (fun j _ => hu.1 j) (Finset.mem_univ i)).trans hu.2

theorem simplex_compact (N : ℕ) : IsCompact (simplex N) := by
  have hset : simplex N = Set.Icc (0 : Fin (N + 1) → ℝ) 1 ∩
      {u | ∑ i, u i ≤ 1} := by
    ext u
    constructor
    · intro hu
      exact ⟨⟨hu.1, simplex_le_one hu⟩, hu.2⟩
    · intro hu
      exact ⟨hu.1.1, hu.2⟩
  rw [hset]
  have hc : Continuous (fun u : Fin (N + 1) → ℝ => ∑ i, u i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  exact isCompact_Icc.inter_right (isClosed_le hc continuous_const)

variable (e : Fin (N + 1) ↪ Fin d) (a b t : ℕ → ℝ) (x₀ x : E d)

def slope (u : Fin (N + 1) → ℝ) : E d :=
  ∑ i, EuclideanSpace.single (e i) (a i.val * u i)

def phi (u : Fin (N + 1) → ℝ) : ℝ :=
  ∑ i, ((a i.val * (x - x₀) (e i) + b i.val) * u i - t i.val / 2 * u i ^ 2)

def value : ℝ :=
  sSup (phi e a b t x₀ x '' simplex N)

theorem slope_inner (u : Fin (N + 1) → ℝ) (h : E d) :
    ⟪slope e a u, h⟫ = ∑ i, a i.val * u i * h (e i) := by
  simp [slope, sum_inner, EuclideanSpace.inner_single_left]

theorem phi_shift (y : E d) (u : Fin (N + 1) → ℝ) :
    phi e a b t x₀ y u = phi e a b t x₀ x u + ⟪slope e a u, y - x⟫ := by
  rw [slope_inner]
  unfold phi
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.sub_apply]
  ring

theorem phi_continuous : Continuous (phi e a b t x₀ x) := by
  unfold phi
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_const.mul (continuous_apply i)).sub
    (continuous_const.mul ((continuous_apply i).pow 2))

theorem exists_maximizer :
    ∃ u ∈ simplex N, phi e a b t x₀ x u = value e a b t x₀ x := by
  exact ((simplex_compact N).image (phi_continuous e a b t x₀ x)).sSup_mem
    ((show (simplex N).Nonempty from ⟨0, zero_mem_simplex N⟩).image _)

variable {e a b t x₀ x} {u : Fin (N + 1) → ℝ}

theorem phi_le_value (hu : u ∈ simplex N) :
    phi e a b t x₀ x u ≤ value e a b t x₀ x :=
  le_csSup ((simplex_compact N).bddAbove_image (phi_continuous e a b t x₀ x).continuousOn)
    (Set.mem_image_of_mem _ hu)

theorem slope_subgrad (hu : u ∈ simplex N)
    (h : phi e a b t x₀ x u = value e a b t x₀ x) :
    Subgrad (value e a b t x₀) x (slope e a u) := by
  intro y
  rw [← h, ← phi_shift]
  exact phi_le_value hu

theorem value_convex (e : Fin (N + 1) ↪ Fin d) (a b t : ℕ → ℝ) (x₀ : E d) :
    ConvexOn ℝ Set.univ (value e a b t x₀) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ p q hp hq hpq
  obtain ⟨u, hu, hm⟩ := exists_maximizer e a b t x₀ (p • x + q • y)
  rw [← hm, smul_eq_mul, smul_eq_mul]
  calc
    _ = p * phi e a b t x₀ x u + q * phi e a b t x₀ y u := by
      unfold phi
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show q = 1 - p by linarith only [hpq]]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (phi_le_value hu) hp)
      (mul_le_mul_of_nonneg_left (phi_le_value hu) hq)

end Inexact
