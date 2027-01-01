import Derivatives

/-! Global model minimization, followed by an exact strict comparison. -/
noncomputable section
namespace CubicStep

def e : Vec := (1, 0)

private theorem difference (z : Vec) :
    model F G H 0 z - model F G H 0 e =
    (z.1 - 1)^2 / 2000 + z.2^2 / 4 +
      (Real.sqrt (normSq z) - 1)^2 * (2 * Real.sqrt (normSq z) + 1) / 12 := by
  have hr := Real.sq_sqrt (nonneg z)
  have he : normSq e = 1 := by norm_num [normSq, e]
  simp only [model, sub_zero, he, Real.sqrt_one, F, G, H, A, dot, act, e,
    Prod.fst_zero, Prod.snd_zero]
  have h : Real.sqrt (normSq z) ^ 2 = z.1 ^ 2 + z.2 ^ 2 := hr
  linarith only [h]

theorem unique (z : Vec) (hz : z ≠ e) : model F G H 0 e < model F G H 0 z := by
  have h := mul_nonneg (sq_nonneg (Real.sqrt (normSq z) - 1))
    (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (Real.sqrt_nonneg (normSq z))) zero_le_one)
  apply sub_pos.mp
  rw [difference]
  by_contra! hn
  apply hz
  apply Prod.ext
  · change z.1 = 1
    nlinarith only [hn, h, sq_nonneg z.2]
  · change z.2 = 0
    nlinarith only [hn, h, sq_nonneg (z.1 - 1)]

theorem violation : F 0 - F e < (5 / 12 : ℝ) * Real.sqrt (Real.sqrt (normSq (G e))) ^ 3 := by
  have hF : F 0 - F e = 701 / 2000 := by norm_num [F, e]
  have hg : normSq (G e) = 4 / 5 := by norm_num [G, act, A, normSq, e]
  rw [hF, hg]
  let t := Real.sqrt (Real.sqrt (4 / 5))
  have ht : t ^ 4 = 4 / 5 := by
    change (Real.sqrt (Real.sqrt ((4 : ℝ) / 5))) ^ 4 = _
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num)]
  have hp : (5 / 12 * t ^ 3) ^ 4 = (5 / 12 : ℝ) ^ 4 * (4 / 5) ^ 3 := by
    rw [← ht]
    ring
  by_contra! hc
  have h := pow_le_pow_left₀ (show 0 ≤ 5 / 12 * t ^ 3 from
    mul_nonneg (by norm_num) (pow_nonneg (Real.sqrt_nonneg _) _)) hc 4
  rw [hp] at h
  norm_num at h

theorem resolution : Claim :=
  ⟨F, G, H, 0, e, first, second, lipschitz, unique, violation⟩

#print axioms CubicStep.resolution

end CubicStep
end
