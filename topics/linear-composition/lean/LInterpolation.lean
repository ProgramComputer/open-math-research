import LModel

/-! Necessary interpolation inequalities, derived from the global hypotheses. -/

noncomputable section
namespace Composition

variable {n : ℕ} {μ : ℝ} {g : V n → ℝ} {G : V n → V n}

/-- Twice the supporting lower estimate multiplied by one minus the curvature. -/
def Q (κ : ℝ) (d p q : V n) :=
  2*(1-κ)*dot q d + sq (p-q) + κ*sq d - 2*κ*dot (p-q) d

/-- We may lower the strong convexity constant to make the final certificate
positive semidefinite in the large-step regime. -/
lemma interp (H : Model μ g G) {κ : ℝ} (hk : 0 ≤ κ) (hkm : κ ≤ μ)
    (hlt : κ < 1) (x y : V n) :
    Q κ (x-y) (G x) (G y) ≤ 2*(1-κ)*(g x - g y) := by
  let b := G x - G y - κ • (x-y)
  let w := (-(1-κ)⁻¹) • b
  have lo : g y + dot (G y) ((x-y)+w) + κ/2 * sq ((x-y)+w) ≤ g (x+w) := by
    have a := H.1 y (x+w)
    rw [show x+w-y = (x-y)+w by rw [add_sub_right_comm]] at a
    linarith only [a, mul_le_mul_of_nonneg_right hkm (snn ((x-y)+w))]
  have hi := upper H (hk.trans hkm) x w
  have h1 : κ*sq (x-y) - 2*dot b w - (1-κ)*sq w ≤
      2*(g x - g y - dot (G y) (x-y)) := by
    unfold b
    simp only [sq, ad, ds, dm, sd, dc] at lo hi ⊢
    linarith only [lo, hi]
  have hc : 0 < 1-κ := sub_pos.mpr hlt
  have hw : (1-κ) * (-2*dot b w - (1-κ)*sq w) = sq b := by
    unfold w sq
    rw [dm, md]
    field_simp
    ring
  have h2 : (1-κ)*κ*sq (x-y) + sq b ≤
      (1-κ) * (2*(g x - g y - dot (G y) (x-y))) := by
    linarith only [hw, mul_le_mul_of_nonneg_left h1 hc.le]
  unfold Q
  unfold b at h2
  simp only [sq, sd, md, dc] at h2 ⊢
  linarith only [h2]

end Composition
