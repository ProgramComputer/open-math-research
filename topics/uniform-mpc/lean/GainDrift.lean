import GainTail
import Mathlib.Algebra.Order.Archimedean.Real.Basic
namespace Gain.Model
variable {X U : Type} (P : Model X U)

/-- One fresh optimization after an arbitrary correction. The old horizon is
n+1, the new one is N+1. Only m steps of the old tail are needed. -/
theorem drift :
    ∃ (m : ℕ) (A K : ℝ), 0 < A ∧ 0 < K ∧
    ∀ n N : ℕ, m ≤ n → m ≤ N → ∀ (x z y : X) (u : U),
    P.V (n+1) z = P.stage z u + P.V n (P.f z u) →
    P.W (P.f x u) + P.V (N+1) y - (P.W x + P.V (n+1) z) ≤
      -(P.a/2) * P.sigma x + A * P.dist x z + K * P.dist y (P.f z u) := by
  let b := P.a/8 / P.S
  have hs := P.hS
  have ha := P.ha
  have hH := P.Hpos
  have hb : 0 < b := by unfold b; positivity
  have heq : b * P.S = P.a / 8 := div_mul_cancel₀ _ hs.ne'
  obtain ⟨A,hA,hc⟩ := P.perturb b hb
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one
    (show 0 < (P.a/8) / ((2*P.S/P.a) * P.H) by positivity) P.qlt
  let E := (2*P.S/P.a) * P.q^m
  have hE : E * P.H < P.a/8 := by
    rw [lt_div_iff₀ (by positivity : 0 < (2*P.S/P.a) * P.H)] at hm
    unfold E
    linarith only [hm]
  have he : 0 ≤ E := mul_nonneg (by positivity) (pow_nonneg P.qpos.le _)
  obtain ⟨K,hK,hcopy⟩ := P.copy b A hb hA hc m
  refine ⟨m+1, A + (P.a/4)*P.F, K, add_pos hA (mul_pos (by positivity) P.hF), hK, ?_⟩
  rintro (_|n) N hn hN x z y u hu
  · omega
  have cy := hcopy n N (by omega) (by omega) (P.f z u) y
  have small : E * P.Y (n+1) (P.f z u) ≤ (P.a/8) * P.sigma z := by
    have hi := P.high (n+1+1) z
    have hy := P.drop (n+1) z u hu
    have h₁ : P.Y (n+1) (P.f z u) ≤ P.H * P.sigma z := by
      linarith only [hi, hy, mul_nonneg ha.le (P.sn z)]
    exact (mul_le_mul_of_nonneg_left h₁ he).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hE.le (P.sn z))
  have extra : b * P.V (n+1+1) z ≤ (P.a/8) * P.sigma z := by
    rw [← heq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (P.upper _ _) hb.le
  have hh := P.comp z x
  rw [P.symm z x] at hh
  rw [hu] at extra ⊢
  unfold E at small
  linarith only [cy, small, extra, P.dissip x u, hc x z u,
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ P.a/4)]

end Gain.Model
