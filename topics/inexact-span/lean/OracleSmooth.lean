import OracleBasic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform upper model for every subgradient

First interpolate the weights of a maximizer with arbitrary feasible
weights. The deficit at the latter weights pays for a quadratic penalty.
Complete a square separately in each coordinate to absorb the change
in the slope. Finally, move the query slightly backwards to handle an
arbitrary subgradient, including at a point with multiple maximizers.
-/

noncomputable section
namespace Inexact

open scoped RealInnerProductSpace

variable {d N : ℕ}

private theorem compare_at_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ r ∈ Set.Ioc (0 : ℝ) 1, f r ≤ g r) : f 0 ≤ g 0 := by
  exact le_on_closure h hf.continuousOn hg.continuousOn
    (show (0 : ℝ) ∈ closure (Set.Ioc 0 1) by
      rw [closure_Ioc zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩)

private theorem simplex_mix {u v : Fin (N + 1) → ℝ} (hu : u ∈ simplex N)
    (hv : v ∈ simplex N) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (fun i => (1 - r) * u i + r * v i) ∈ simplex N := by
  have hs := sub_nonneg.mpr hr.2
  refine ⟨fun i => add_nonneg (mul_nonneg hs (hu.1 i)) (mul_nonneg hr.1.le (hv.1 i)), ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hu.2 hs, mul_le_mul_of_nonneg_left hv.2 hr.1.le]

private def penalty (t : ℕ → ℝ) (u v : Fin (N + 1) → ℝ) : ℝ :=
  ∑ i, t i.val / 2 * (v i - u i) ^ 2

/-- A quadratic deficit bound obtained by taking the right limit of the
secant inequality at zero. It requires no differentiability of the maximum. -/
private theorem maximizer_penalty {e : Fin (N + 1) ↪ Fin d} {a b t : ℕ → ℝ}
    {x₀ w : E d} {u v : Fin (N + 1) → ℝ} (hu : u ∈ simplex N) (hv : v ∈ simplex N)
    (hm : phi e a b t x₀ w u = value e a b t x₀ w) :
    phi e a b t x₀ w v + penalty t u v ≤ phi e a b t x₀ w u := by
  let f := fun r : ℝ => phi e a b t x₀ w v + (1 - r) * penalty t u v
  have hf : Continuous f :=
    continuous_const.add ((continuous_const.sub continuous_id).mul continuous_const)
  have h : ∀ r ∈ Set.Ioc (0 : ℝ) 1, f r ≤ phi e a b t x₀ w u := by
    intro r hr
    have hmix : (1 - r) * phi e a b t x₀ w u + r * f r =
        phi e a b t x₀ w (fun i => (1 - r) * u i + r * v i) := by
      simp only [f, phi, penalty, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hle := hmix.le.trans ((phi_le_value (simplex_mix hu hv hr)).trans hm.ge)
    apply (mul_le_mul_iff_right₀ hr.1).mp
    linarith only [hle]
  simpa only [f, sub_zero, one_mul] using compare_at_zero hf continuous_const h

private theorem simplex_diameter {u v : Fin (N + 1) → ℝ} (hu : u ∈ simplex N)
    (hv : v ∈ simplex N) : ∑ i, (v i - u i) ^ 2 ≤ 2 := by
  calc
    _ ≤ ∑ i, (u i + v i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      linarith only [mul_le_mul_of_nonneg_left (simplex_le_one hu i) (hu.1 i),
        mul_le_mul_of_nonneg_left (simplex_le_one hv i) (hv.1 i),
        mul_nonneg (hu.1 i) (hv.1 i)]
    _ ≤ 2 := by rw [Finset.sum_add_distrib]; linarith only [hu.2, hv.2]

private theorem selected_squares (e : Fin (N + 1) ↪ Fin d) (h : E d) :
    ∑ i, h (e i) ^ 2 ≤ ‖h‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ = ∑ j ∈ Finset.univ.map e, h j ^ 2 := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => sq_nonneg (h j))

/-- Complete the square with L = δ^q / κ. The residual δ is charged
only in proportion to the squared displacement of the simplex weights. -/
private theorem coordinate_square {L a t δ : ℝ} (hL : 0 < L) (hb : L * a ^ 2 ≤ t + δ)
    (c u v h : ℝ) :
    c * (a * v * h - a * u * h) - t / 2 * (v - u) ^ 2 ≤
      δ / 2 * (v - u) ^ 2 + c ^ 2 / (2 * L) * h ^ 2 := by
  have h2L : 0 < 2 * L := by positivity
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb (sq_nonneg (v - u))) hL.le
  apply (mul_le_mul_iff_right₀ h2L).mp
  rw [mul_add, ← mul_assoc (2 * L) (c ^ 2 / (2 * L)), mul_div_cancel₀ _ h2L.ne']
  linarith only [hmul, sq_nonneg (L * a * (v - u) - c * h)]

private theorem slope_error {e : Fin (N + 1) ↪ Fin d} {a t : ℕ → ℝ}
    {u v : Fin (N + 1) → ℝ} {L δ : ℝ} (hu : u ∈ simplex N) (hv : v ∈ simplex N)
    (hL : 0 < L) (hδ : 0 < δ)
    (hb : ∀ i : Fin (N + 1), L * a i.val ^ 2 ≤ t i.val + δ) (c : ℝ) (h : E d) :
    c * (⟪slope e a v, h⟫ - ⟪slope e a u, h⟫) - penalty t u v ≤
      δ + c ^ 2 / (2 * L) * ‖h‖ ^ 2 := by
  rw [slope_inner, slope_inner, ← Finset.sum_sub_distrib, Finset.mul_sum, penalty,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, (δ / 2 * (v i - u i) ^ 2 + c ^ 2 / (2 * L) * h (e i) ^ 2) :=
      Finset.sum_le_sum fun i _ => coordinate_square hL (hb i) c (u i) (v i) (h (e i))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (selected_squares e h) (by positivity))
      linarith only [mul_le_mul_of_nonneg_left (simplex_diameter hu hv) hδ.le]

/-- A maximizer slightly behind the query has no larger slope in the
query direction than *any* subgradient at the query. -/
private theorem backwards_slope {f : E d → ℝ} {x h z s : E d} {ε : ℝ}
    (hε : 0 < ε) (hz : Subgrad f x z) (hs : Subgrad f (x - ε • h) s) :
    ⟪s, h⟫ ≤ ⟪z, h⟫ := by
  have h₁ := hz (x - ε • h)
  have h₂ := hs x
  rw [inner_sub_right, inner_sub_right, real_inner_smul_right] at h₁
  rw [sub_sub_cancel, real_inner_smul_right] at h₂
  apply (mul_le_mul_iff_right₀ hε).mp
  linarith only [h₁, h₂]

private theorem query_error {e : Fin (N + 1) ↪ Fin d} {a b t : ℕ → ℝ}
    {x₀ x z : E d} {L δ : ℝ} (y : E d) (hz : Subgrad (value e a b t x₀) x z)
    (hL : 0 < L) (hδ : 0 < δ)
    (hb : ∀ i : Fin (N + 1), L * a i.val ^ 2 ≤ t i.val + δ) {ε : ℝ} (hε : 0 < ε) :
    value e a b t x₀ y ≤ value e a b t x₀ x + ⟪z, y - x⟫ +
      (δ + (1 + ε) ^ 2 / (2 * L) * ‖y - x‖ ^ 2) := by
  let w := x - ε • (y - x)
  obtain ⟨u, hu, hmu⟩ := exists_maximizer e a b t x₀ w
  obtain ⟨v, hv, hmv⟩ := exists_maximizer e a b t x₀ y
  have hs := backwards_slope (h := y - x) hε hz (slope_subgrad hu hmu)
  have hux : phi e a b t x₀ w u + ε * ⟪slope e a u, y - x⟫ ≤ value e a b t x₀ x := by
    have h := phi_shift e a b t x₀ w x u
    rw [show x - w = ε • (y - x) from sub_sub_cancel _ _, real_inner_smul_right] at h
    exact h.ge.trans (phi_le_value hu)
  have hyv : value e a b t x₀ y = phi e a b t x₀ w v +
      (1 + ε) * ⟪slope e a v, y - x⟫ := by
    rw [← hmv, phi_shift e a b t x₀ w y v]
    have hw : y - w = y - x + ε • (y - x) := by
      dsimp [w]
      rw [sub_sub_eq_add_sub, add_sub_right_comm]
    rw [hw, inner_add_right, real_inner_smul_right]
    ring
  have hp := maximizer_penalty hu hv hmu
  have he := slope_error (e := e) hu hv hL hδ hb (1 + ε) (y - x)
  linarith only [hs, hux, hyv, hp, he]

theorem value_smooth (e : Fin (N + 1) ↪ Fin d) (a b t : ℕ → ℝ) (x₀ : E d)
    {κ q : ℝ} (hκ : 0 < κ)
    (hbound : ∀ i : Fin (N + 1), ∀ δ : ℝ, 0 < δ → δ ^ q * a i.val ^ 2 / κ ≤ t i.val + δ) :
    Smooth κ q (value e a b t x₀) := by
  intro x y z hz δ hδ
  have hL := div_pos (Real.rpow_pos_of_pos hδ q) hκ
  have hb : ∀ i : Fin (N + 1), δ ^ q / κ * a i.val ^ 2 ≤ t i.val + δ := by
    intro i
    rw [div_mul_eq_mul_div]
    exact hbound i δ hδ
  let g := fun ε : ℝ => value e a b t x₀ x + ⟪z, y - x⟫ +
    (δ + (1 + ε) ^ 2 / (2 * (δ ^ q / κ)) * ‖y - x‖ ^ 2)
  have hg : Continuous g :=
    continuous_const.add (continuous_const.add
      ((((continuous_const.add continuous_id).pow 2).div_const _).mul continuous_const))
  have h : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, value e a b t x₀ y ≤ g ε :=
    fun _ hε => query_error y hz hL hδ hb hε.1
  have hlim : value e a b t x₀ y ≤ g 0 := compare_at_zero continuous_const hg h
  have hcoef : (1 + (0 : ℝ)) ^ 2 / (2 * (δ ^ q / κ)) * ‖y - x‖ ^ 2 =
      κ * ‖y - x‖ ^ 2 / (2 * δ ^ q) := by
    rw [add_zero, one_pow, ← mul_div_assoc, div_div_eq_mul_div, one_mul, div_mul_eq_mul_div]
  unfold g at hlim
  rw [hcoef] at hlim
  linarith only [hlim]

end Inexact
