import LSquares
import LParameters

/-! The claimed one-step value is a genuine upper bound on every scaling. -/
namespace Composition

private lemma stationary {n : ℕ} {g : V n → ℝ} {G : V n → V n}
    (H : Model (11/27) g G) (z : V n) (hz : ∀ y, g z ≤ g y) : G z = 0 := by
  have d := upper H (by norm_num) z ((-1:ℝ) • G z)
  rw [md, sq, dm, md] at d
  apply sz
  unfold sq
  linarith only [d, hz (z+(-1:ℝ) • G z)]

theorem scalar : ScalarBound (11/27) (25/18) (243/3200) := by
  intro n α hα g G H x z hz hstart
  by_cases h : α = 0
  · subst α
    simp only [zero_smul, sub_self]
    norm_num
  have hm (y : V n) : g (α • z) ≤ g y := by
    have he : α • (α⁻¹ • y) = y := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    exact he ▸ (hz (α⁻¹ • y))
  let t := 25/18 * α^2
  have ht : 0 < t := mul_pos (by norm_num) (sq_pos_of_ne_zero h)
  have ht' : t ≤ 25/18 := by unfold t; linarith
  obtain ⟨κ,A,D,hk,hkm,ha,hd,ha0,hd0,hc,hb⟩ := parameters ht ht'
  have he : α • (x - (25/18:ℝ) • (α • G (α • x))) =
      α • x - t • G (α • x) := by
    funext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, t]
    ring
  rw [he]
  have hdistance : sq (α • x - α • z) ≤ α^2 := by
    rw [← smul_sub, sq, dm, md, ← mul_assoc, ← pow_two]
    exact mul_le_of_le_one_right (sq_nonneg _) hstart
  have hs := step_estimate H (α • x) (α • z) (stationary H _ hm)
    hk hkm (by linarith) ha hd ha0 hd0 hc
  have hgap := hs.trans (mul_le_mul_of_nonneg_left hdistance (sq_nonneg A))
  apply le_of_mul_le_mul_left _ (mul_pos (show (0:ℝ) < 2 by norm_num) hd0)
  unfold t at hb
  linarith only [hgap, hb]

end Composition
