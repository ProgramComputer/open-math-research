import AdmmData

/-! A one-step form of the weighted interpolation argument of
Zamani, Abbaszadehpeivasti and de Klerk. The free vector Y will be the
final first-block image. -/
open scoped InnerProductSpace
namespace Admm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def pot (k : ℝ) (x z u d Y : H) (F G : ℝ) : ℝ :=
  ‖u + k • (x + z)‖ ^ 2 +
  2 * ⟪Y - x, u + k • (x + z) - (k - 1) • d⟫_ℝ +
  (k - 1)^2 * ‖d‖^2 - 2 * ((k - 1) * F + k * G) - k * ‖Y‖^2

def diffWeight (k : ℝ) := 2*k^2 - 3*k - 1

set_option maxHeartbeats 3000000 in
private lemma identity_step (k a b : ℝ) (x z X Z v d Y : H) (F G f g : ℝ) :
    let u := v + (X + Z)
    let e := Z - z
    pot k x z u d Y F G - pot (k+1) X Z v e Y f g =
      (2*f - a*‖X‖^2) + (2*g - b*‖Z‖^2) +
      (k^2-1)*(2*(f-F)-2*⟪u+d,X-x⟫_ℝ-a*‖X-x‖^2) +
      (k^2-k)*(2*(F-f)-2*⟪v+e,x-X⟫_ℝ-a*‖x-X‖^2) +
      (k^2+k)*(2*(g-G)-2*⟪u,Z-z⟫_ℝ-b*‖Z-z‖^2) +
      k^2*(2*(G-g)-2*⟪v,z-Z⟫_ℝ-b*‖z-Z‖^2) +
      (a-1)*‖X‖^2 + b*‖Z‖^2 + 2*⟪Y,X⟫_ℝ +
      diffWeight k * ‖X-x‖^2 +
      (a-1)*(2*k^2-k-1)*‖X-x‖^2 + b*(2*k^2+k)*‖Z-z‖^2 +
      ‖(k-1) • d + (k+1) • X - k • x - Y‖^2 := by
  simp only [pot, diffWeight, ← real_inner_self_eq_norm_sq, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_right, real_inner_comm]
  ring

theorem step_bound {k a b : ℝ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 0 < b)
    (x z X Z u v d Y : H) (F G f g : ℝ)
    (hu : u = v + (X+Z))
    (lf : 0 ≤ 2*f - a*‖X‖^2) (lg : 0 ≤ 2*g - b*‖Z‖^2)
    (ff : 0 ≤ 2*(f-F)-2*⟪u+d,X-x⟫_ℝ-a*‖X-x‖^2)
    (fr : 0 ≤ 2*(F-f)-2*⟪v+(Z-z),x-X⟫_ℝ-a*‖x-X‖^2)
    (gf : 0 ≤ 2*(g-G)-2*⟪u,Z-z⟫_ℝ-b*‖Z-z‖^2)
    (gr : 0 ≤ 2*(G-g)-2*⟪v,z-Z⟫_ℝ-b*‖z-Z‖^2) :
    pot (k+1) X Z v (Z-z) Y f g + (a-1)*‖X‖^2 + b*‖Z‖^2 + 2*⟪Y,X⟫_ℝ +
      diffWeight k * ‖X-x‖^2 + ‖(k-1) • d + (k+1) • X - k • x - Y‖^2 ≤
    pot k x z u d Y F G := by
  subst u
  have hs := identity_step k a b x z X Z v d Y F G f g
  have c : 0 ≤ k^2-k := by nlinarith
  have c' : 0 ≤ k^2-1 := by nlinarith
  have c'' : 0 ≤ k^2+k := by nlinarith
  have r := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha)
    (show 0 ≤ 2*k^2-k-1 by linarith)) (sq_nonneg ‖X-x‖)
  have s := mul_nonneg (mul_nonneg hb.le
    (show 0 ≤ 2*k^2+k by nlinarith)) (sq_nonneg ‖Z-z‖)
  linarith only [hs, lf, lg, mul_nonneg c' ff, mul_nonneg c fr,
    mul_nonneg c'' gf, mul_nonneg (sq_nonneg k) gr, r, s]

end Admm
