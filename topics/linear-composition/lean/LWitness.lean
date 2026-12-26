import LDots
import Mathlib.Algebra.BigOperators.Fin

/-!
The squared positive part changes curvature across the line with normal
(18,1). The diagonal contraction acts along different axes. The scalar
estimates below check the change of curvature even across the line.
-/

noncomputable section
namespace Composition

private lemma hinge_support (s t : ℝ) :
    (max t 0)^2 - (max s 0)^2 - 2 * max s 0 * (t - s) ≤ (t - s)^2 := by
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · rw [max_eq_left hs, max_eq_left ht]
    linarith
  · rw [max_eq_left hs, max_eq_right ht]
    linarith [sq_nonneg t]
  · rw [max_eq_right hs, max_eq_left ht]
    linarith [sq_nonneg s, mul_nonpos_of_nonpos_of_nonneg hs ht]
  · rw [max_eq_right hs, max_eq_right ht]
    linarith [sq_nonneg (t - s)]

private lemma hinge_diff (s t : ℝ) :
    (max s 0 - max t 0)^2 ≤ (max s 0 - max t 0) * (s - t) := by
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · rw [max_eq_left hs, max_eq_left ht, pow_two]
  · rw [max_eq_left hs, max_eq_right ht]
    linarith [mul_nonpos_of_nonneg_of_nonpos hs ht]
  · rw [max_eq_right hs, max_eq_left ht]
    linarith [mul_nonpos_of_nonpos_of_nonneg hs ht]
  · rw [max_eq_right hs, max_eq_right ht]
    simp

private def plane (y : V 2) := 18 * y 0 + y 1 - 4

private def hinge (y : V 2) := max (plane y) 0

private def loss (y : V 2) := sq y / 2 - 8 / (27 * 325) * (hinge y)^2

private def grad (y : V 2) : V 2 :=
  fun i => y i - 16 / (27 * 325) * hinge y * (if i = 0 then 18 else 1)

private def scale (y : V 2) : V 2 :=
  fun i => (if i = 0 then 2 / 3 else 1) * y i

private def start : V 2 := fun i => if i = 0 then 12 / 13 else 5 / 13

private lemma loss_model : Model (11/27) loss grad := by
  constructor
  · intro x y
    have h : (hinge y)^2 - (hinge x)^2 - 2 * hinge x * (plane y - plane x) ≤
        (plane y - plane x)^2 := hinge_support _ _
    unfold plane at h
    norm_num [loss, grad, sq, dot, Fin.sum_univ_two]
    linarith only [h, sq_nonneg (y 0 - x 0 - 18 * (y 1 - x 1))]
  · intro x y
    have h : (hinge x - hinge y)^2 ≤ (hinge x - hinge y) * (plane x - plane y) :=
      hinge_diff _ _
    unfold plane at h
    norm_num [grad, sq, dot, Fin.sum_univ_two]
    linarith only [h, sq_nonneg (hinge x - hinge y)]

private lemma loss_min (x : V 2) : loss (scale 0) ≤ loss (scale x) := by
  have h := loss_model.1 (scale 0) (scale x)
  have hz : grad (scale 0) = 0 := by
    funext i
    norm_num [grad, scale, hinge, plane]
  rw [hz, dz] at h
  linarith [snn (scale x - scale 0)]

private lemma loss_large :
    243/3200 < loss (scale (start - (25/18 : ℝ) • scale (grad (scale start)))) -
      loss (scale 0) := by
  norm_num [loss, sq, dot, Fin.sum_univ_two, start, scale, hinge, plane, grad, max_def]

private lemma scale_linear : LinearMapOn scale := by
  constructor
  · intro x y
    funext i
    simp only [scale, Pi.add_apply, mul_add]
  · intro c x
    funext i
    simp only [scale, Pi.smul_apply, smul_eq_mul]
    ring

private lemma scale_adjoint (x y : V 2) : dot (scale x) y = dot x (scale y) := by
  norm_num [scale, dot, Fin.sum_univ_two]
  ring

private lemma scale_contraction : Contraction scale scale := by
  refine ⟨scale_linear, scale_linear, scale_adjoint, ?_⟩
  intro x
  norm_num [scale, sq, dot, Fin.sum_univ_two]
  linarith [sq_nonneg (x 0)]

private lemma scale_symmetric : Symmetric 0 scale := by
  refine ⟨scale_adjoint, ?_⟩
  intro x
  norm_num [scale, sq, dot, Fin.sum_univ_two]
  constructor <;> linarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- A two-dimensional example with M = A = diag(2/3,1), initial point
(12,5)/13 and minimizer zero. -/
theorem witness :
    ∃ (M A : V 2 → V 2) (g : V 2 → ℝ) (G : V 2 → V 2) (x z : V 2),
      Contraction M A ∧ Symmetric 0 M ∧ Model (11/27) g G ∧
      (∀ y, g (M z) ≤ g (M y)) ∧ sq (x - z) ≤ 1 ∧
      243/3200 < g (M (x - (25/18 : ℝ) • A (G (M x)))) - g (M z) := by
  refine ⟨scale, scale, loss, grad, start, 0, scale_contraction, scale_symmetric,
    loss_model, loss_min, ?_, loss_large⟩
  norm_num [sq, dot, Fin.sum_univ_two, start]

#print axioms witness

end Composition
