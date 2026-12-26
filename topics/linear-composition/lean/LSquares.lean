import LInterpolation

/-! Three supporting inequalities give a weighted sum of two squares. -/

noncomputable section
namespace Composition

variable {n : ℕ}

set_option maxHeartbeats 1200000 in
lemma squares (x p q : V n) (κ t : ℝ) :
    let A := 1 - κ*t
    let D := A^2 + t*(1+A)
    let y := x - t • p
    D*(1+A)*(A*Q κ (0-x) 0 p + Q κ (0-y) 0 q + A*Q κ (x-y) p q) +
        (1-κ)*A^2*(1+A)^2*sq x =
      D * sq ((1+A) • q + (t*(1+A)-A) • p - x) +
        (1+2*A-t*(1+A))*sq (D • p - x) := by
  dsimp only
  simp only [Q, sq, sd, ad, md, zd, dc]
  ring

/-- One step of length t in the original variables of g.
A is the contraction factor of a quadratic with curvature κ. -/
lemma step_estimate {μ : ℝ} {g : V n → ℝ} {G : V n → V n} (H : Model μ g G)
    (x z : V n) (hz : G z = 0) {κ t A D : ℝ}
    (hk : 0 ≤ κ) (hkm : κ ≤ μ) (hlt : κ < 1)
    (ha : A = 1-κ*t) (hd : D = A^2+t*(1+A))
    (ha0 : 0 ≤ A) (hd0 : 0 < D) (hc : 0 ≤ 1+2*A-t*(1+A)) :
    2*D*(g (x - t • G x)-g z) ≤ A^2 * sq (x-z) := by
  let p := G x
  let y := x - t • p
  let q := G y
  have h1 := interp H hk hkm hlt z x
  have h2 := interp H hk hkm hlt z y
  have h3 := interp H hk hkm hlt x y
  rw [hz, show z-x = 0-(x-z) by rw [zero_sub, neg_sub]] at h1
  have ey : y-z = (x-z)-t • p := sub_right_comm x (t • p) z
  rw [hz, show z-y = 0-(y-z) by rw [zero_sub, neg_sub], ey] at h2
  rw [show x-y = (x-z)-(y-z) by rw [sub_sub_sub_cancel_right], ey] at h3
  let w := (x-z)-t • p
  let S := A*Q κ (0-(x-z)) 0 p + Q κ (0-w) 0 q + A*Q κ ((x-z)-w) p q
  have hS : S ≤ 2*(1-κ)*(1+A)*(g z - g y) := by
    unfold S w q p
    linarith only [mul_le_mul_of_nonneg_left h1 ha0, h2, mul_le_mul_of_nonneg_left h3 ha0]
  have hid : D*(1+A)*S + (1-κ)*A^2*(1+A)^2*sq (x-z) =
      D * sq ((1+A) • q + (t*(1+A)-A) • p - (x-z)) +
        (1+2*A-t*(1+A))*sq (D • p - (x-z)) := by
    unfold S w
    rw [hd, ha]
    exact squares (x-z) p q κ t
  have hp : 0 < 1+A := by linarith
  have hs : 0 ≤ D*(1+A)*S + (1-κ)*A^2*(1+A)^2*sq (x-z) := by
    rw [hid]
    exact add_nonneg (mul_nonneg hd0.le (snn _)) (mul_nonneg hc (snn _))
  apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr hlt) (pow_pos hp 2))
  change (1-κ)*(1+A)^2*(2*D*(g y - g z)) ≤ _
  linarith only [hs, mul_le_mul_of_nonneg_left hS (mul_pos hd0 hp).le]

end Composition
