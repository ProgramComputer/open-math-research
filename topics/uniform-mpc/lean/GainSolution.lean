import GainDrift
import GainSum

namespace Gain

theorem uniform : UniformGain := by
  intro X U P R
  obtain ⟨m,A,K,hA,hK,hd⟩ := P.drift
  let J := 2*(R.ρ*R.h/R.l)+2*P.D
  let T := 2*(R.g/R.l)
  let B₀ := P.B+2*P.S+P.S*P.F
  have ha := P.ha
  have hs := P.hS
  have hf := P.hF
  have hb := P.hB
  have hD := P.hD
  have hnρ := R.hn
  have hl := R.hl
  have hh := R.hh
  have hg := R.hg
  obtain ⟨C,G,hC,hG,hacc⟩ := accumulate (P.a/2) (A+K*J) (K*T) R.l R.h R.g R.ρ B₀
    (by positivity) (by unfold J; positivity) (by unfold T; positivity)
    hl hh hg hnρ R.hs (by unfold B₀; positivity)
  refine ⟨m,C,G,hC,hG,?_⟩
  intro n x z u e v O hn hx hu hv he hlo hhi ho
  let Y (t : ℕ) := P.W (x t)+P.V (n t+1) (z t)
  have en (t : ℕ) := (P.dn (x t) (z t)).trans (he t)
  have initial : Y 0 ≤ B₀ * (P.sigma (x 0)+e 0) := by
    have comp := P.comp (z 0) (x 0)
    rw [P.symm (z 0) (x 0)] at comp
    unfold Y B₀
    linarith only [P.storage (x 0), P.upper (n 0+1) (z 0),
      mul_le_mul_of_nonneg_left comp hs.le,
      mul_le_mul_of_nonneg_left (he 0) (mul_pos hs hf).le,
      mul_nonneg hb.le (en 0), mul_nonneg hs.le (en 0),
      mul_nonneg (mul_pos hs hf).le (P.sn (x 0))]
  have drift (t : ℕ) : Y (t+1) - Y t ≤
      -(P.a/2) * P.sigma (x t) + (A+K*J)*e t + K*T*v t := by
    have ee : e (t+1) ≤ R.ρ*R.h/R.l * e t + R.g/R.l * v t := by
      apply le_of_mul_le_mul_left _ R.hl
      rw [mul_add, ← mul_assoc R.l, mul_div_cancel₀ _ R.hl.ne',
        ← mul_assoc R.l, mul_div_cancel₀ _ R.hl.ne']
      linarith only [hlo (t+1), ho t, mul_le_mul_of_nonneg_left (hhi t) R.hn]
    have tri := P.tri (z (t+1)) (x (t+1)) (P.f (z t) (u t))
    rw [P.symm (z (t+1)) (x (t+1))] at tri
    have st := P.step (x t) (z t) (u t)
    rw [← hx t] at st
    have dc : P.dist (z (t+1)) (P.f (z t) (u t)) ≤ J*e t + T*v t := by
      unfold J T
      linarith only [tri, he (t+1), ee, st, mul_le_mul_of_nonneg_left (he t) P.hD.le]
    have h := hd (n t) (n (t+1)) (hn t) (hn (t+1)) (x t) (z t) (z (t+1)) (u t) (hu t)
    unfold Y
    rw [hx t]
    linarith only [h, mul_le_mul_of_nonneg_left dc hK.le, mul_le_mul_of_nonneg_left (he t) hA.le]
  exact hacc (fun t => P.sigma (x t)) e v Y O (fun t => P.sn _) en hv
    (fun t => add_nonneg (P.wn _) (P.vn _ _)) initial hlo hhi ho drift

#print axioms uniform

end Gain
