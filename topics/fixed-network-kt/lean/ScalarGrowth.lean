import ScalarRules

/-! A uniform sublinear terminal bound for scalar KT. -/
namespace Gossip

private theorem center (T : ℕ) : 1 ≤ (T + 1 : ℝ) * F T 0 := by
  induction T using Nat.twoStepInduction with
  | zero => simp [F_zero]
  | one =>
    rw [F]
    norm_num [Real.Gamma_one]
    have hp := Real.pi_pos
    field_simp
    linarith only [Real.pi_le_four]
  | more n ih _ =>
    have ha : |(0:ℝ)| ≤ n := by simp
    have hb : |(0:ℝ)+1| ≤ (↑(n+1:ℕ) : ℝ) := by simp
    rw [show F (n+2) 0 = F ((n+1)+1) (0+1-1) by ring_nf,
      F_minus _ hb]
    unfold h
    rw [F_plus _ ha]
    unfold h
    push_cast
    simp only [zero_mul, zero_div, add_zero, zero_add]
    have hf := F_pos n ha
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ n+1+1 by positivity), hf]

private theorem at_least_center (T : ℕ) {s : ℝ} (hs : |s| ≤ T) : F T 0 ≤ F T s := by
  let x := ((T:ℝ)+1+s)/2
  let y := ((T:ℝ)+1-s)/2
  let z := ((T:ℝ)+1)/2
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  have hx : 0 < x := by unfold x; linarith
  have hy : 0 < y := by unfold y; linarith
  have hz : 0 < z := by unfold z; positivity
  have hxy := Real.convexOn_log_Gamma.2 (show x ∈ Set.Ioi (0 : ℝ) from hx)
    (show y ∈ Set.Ioi (0 : ℝ) from hy) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, Function.comp_apply] at hxy
  rw [show (1:ℝ)/2*x + 1/2*y = z by unfold x y z; ring] at hxy
  have gx := Real.Gamma_pos_of_pos hx
  have gy := Real.Gamma_pos_of_pos hy
  have gz := Real.Gamma_pos_of_pos hz
  simp only [F, add_zero, sub_zero, mul_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.log_le_log_iff (mul_pos gz gz) (mul_pos gx gy),
    Real.log_mul gz.ne' gz.ne', Real.log_mul gx.ne' gy.ne']
  linarith only [hxy]

private theorem even_F (T : ℕ) (s : ℝ) : F T |s| = F T s := by
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs]
  · simp only [abs_of_nonpos hs, F, ← sub_eq_add_neg, sub_neg_eq_add, mul_right_comm]

/-- Each step of length two on the right tail gives a fixed multiplicative gain. -/
private theorem step (T : ℕ) {c s : ℝ} (hc : 0 < c) (hs : c*T ≤ s) (ht : s+2 ≤ T) :
    (1+c)*F T s ≤ F T (s+2) := by
  have hs0 : 0 ≤ s := (show (0:ℝ) ≤ c*T by positivity).trans hs
  cases T with
  | zero => simp only [Nat.cast_zero] at ht; linarith
  | succ n =>
    have hd : |s+1| ≤ n := by
      rw [abs_of_nonneg (by positivity)]
      push_cast at ht
      linarith
    have hf := F_pos n hd
    rw [show s+2 = s+1+1 by ring, F_plus _ hd, show F (n+1) s = F (n+1) (s+1-1) by ring_nf,
      F_minus _ hd]
    unfold h
    push_cast at hs
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hs hf.le, mul_nonneg hc.le
      (mul_nonneg hs0 hf.le), mul_nonneg hc.le hf.le, mul_nonneg hs0 hf.le, hf]

private theorem tail (T k : ℕ) {c s : ℝ} (hc : 0 < c) (hs : c*T+2*k ≤ s) (ht : s ≤ T) :
    (1+c)^k ≤ (T+1:ℝ)*F T s := by
  induction k generalizing s with
  | zero =>
    have hs0 : 0 ≤ s := (show (0:ℝ) ≤ c*T+2*(↑(0:ℕ):ℝ) by positivity).trans hs
    rw [pow_zero]
    exact (center T).trans (mul_le_mul_of_nonneg_left
      (at_least_center T (by rwa [abs_of_nonneg hs0])) (by positivity))
  | succ k ih =>
    push_cast at hs
    have ha : c*T+2*k ≤ s-2 := by linarith
    have hb := step T hc (s := s-2) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
    rw [show s-2+2 = s by ring] at hb
    rw [pow_succ, mul_comm]
    refine (mul_le_mul_of_nonneg_left (ih ha (by linarith)) (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- A cubic lower bound is enough after paying the loss at the center. Use
three blocks of Bernoulli's inequality to avoid choosing logarithmic cutoffs. -/
private theorem cubic (T : ℕ) {c s : ℝ} (hc : 0 < c) (h1 : c ≤ 1)
    (hs : 2*c*T ≤ |s|) (ht : |s| ≤ T) :
    (c*c/6*T)^3 ≤ (T+1:ℝ)*F T s := by
  let k := ⌊c*T/6⌋₊
  have hk : (k:ℝ) ≤ c*T/6 := Nat.floor_le (by positivity)
  have hk' : c*T/6 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hpow : c*c/6*T ≤ (1+c)^k := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ c) k)
    linarith only [mul_le_mul_of_nonneg_left hk'.le hc.le, h1]
  have htail := tail T (k*3) hc (s:=|s|) (by push_cast; linarith) ht
  rw [even_F, pow_mul] at htail
  exact le_trans (pow_le_pow_left₀ (by positivity) hpow 3) htail

/-- The terminal KT payoff pays for the comparator term uniformly on the
admissible interval, with arbitrary positive linear tolerance. -/
theorem sublinear (e u δ : ℝ) (he : 0 < e) (hd : 0 < δ) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ s : ℝ, |s| ≤ T → e + u*s - e * F T s ≤ δ * T := by
  let c := δ/(4*(1+|u|+δ))
  have hc : 0 < c := by unfold c; positivity
  have ha := abs_nonneg u
  have hc1 : c ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hcu : |u| * (2*c) ≤ δ/2 := by
    unfold c
    field_simp
    nlinarith
  let b := c*c/6
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (max (2*e/δ) (2 * |u| / (e*b^3))))
  refine ⟨N, ?_⟩
  intro T hT s hs
  have hh := hN.trans (Nat.cast_le.mpr hT)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hh
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  have he' := (div_le_iff₀ hd).mp h₃
  have ht : 0 < (T:ℝ) := by linarith
  have hus : u*s ≤ |u| * |s| := by rw [← abs_mul]; exact le_abs_self _
  rcases le_total |s| (2*c*T) with hl|hr
  · have hu : u*s ≤ δ/2*T := calc
      _ ≤ |u| * (2*c*T) := hus.trans (mul_le_mul_of_nonneg_left hl ha)
      _ ≤ δ/2*T := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcu ht.le
    linarith only [hu, he', mul_pos he (F_pos T hs)]
  · have h₅ := (div_le_iff₀ (by positivity : 0 < e*b^3)).mp h₄
    have h₆ : (b*T)^3 ≤ (T+1:ℝ)*F T s := cubic T hc hc1 hr hs
    have hu : u*s ≤ e*F T s := calc
      _ ≤ |u| * T := hus.trans (mul_le_mul_of_nonneg_left hs ha)
      _ ≤ e*F T s := by
        apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*T by positivity)
        linarith only [mul_le_mul_of_nonneg_right h₅ (sq_nonneg (T:ℝ)),
          mul_le_mul_of_nonneg_left h₆ he.le,
          mul_le_mul_of_nonneg_right h₁ (mul_pos he (F_pos T hs)).le]
    linarith only [hu,he',he]

end Gossip
