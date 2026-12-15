import KtTail
import KtLevels

/-! Both kink intercepts can be fixed at the nominal value before seeing
the communication counts. The slope perturbation depends only on the cap. -/
namespace Split
noncomputable section

def amp (n B : ℕ) := (1/2 : ℝ)^B / (32 * ((n:ℝ)+2)^2)
def intercept (F : K) (n : ℕ) := (↑(n+1):ℝ) * F (n+1) (n+1 : ℕ) / ((↑(n+1):ℝ)+1)

lemma small (n B : ℕ) :
    0 < amp n B ∧ amp n B ≤ 1 ∧ (amp n B)^2 ≤ 1/2 ∧
    ((↑(n+2):ℝ)+1)*(amp n B)^2 ≤ 1 ∧ (↑(n+1):ℝ)*(amp n B)^2 ≤ 1/2 := by
  have hn : 0 ≤ (n:ℝ) := by positivity
  have h₁ : 0 < amp n B := by unfold amp; positivity
  have h₂ : ((n:ℝ)+3)*amp n B ≤ 1/2 := by
    unfold amp
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have b : (1/2 : ℝ)^B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    apply (mul_le_of_le_one_right (by positivity) b).trans
    nlinarith
  have h₃ : amp n B ≤ 1/2 := by nlinarith
  have h₄ : (amp n B)^2 ≤ amp n B := by nlinarith
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (n:ℝ)+3 by positivity)
  push_cast
  exact ⟨h₁, by linarith, by linarith, by linarith, by linarith [sq_nonneg (amp n B)]⟩

lemma split_play {F : K} (h : Rules F) (q : ℕ → ℕ) (n B : ℕ)
    (hs : state q (signal n (amp n B)) (n+1) =
      symm ((n:ℝ)+1-(amp n B)^2) (damp q n * amp n B)) :
    ∃ X Y : ℝ, play F q (signal n (amp n B)) (n+1) = symm X Y ∧
      0 ≤ X ∧ X ≤ intercept F n ∧ 0 ≤ Y ∧
      (q n ≤ B → (1/2 : ℝ)^B * amp n B * F (n+2) (n+2 : ℕ) /
        (8*((n:ℝ)+2)) ≤ Y/2) := by
  obtain ⟨hd,_,hd2,_,hd3⟩ := small n B
  let d := amp n B
  let y := damp q n * d
  let a := (↑(n+1) : ℝ)
  let x := a-d^2
  let z := magnitude x y
  have ha : 1 ≤ a := by unfold a; push_cast; simp
  have hx : 0 ≤ x := by change d^2 ≤ 1/2 at hd2; unfold x; linarith
  have hy : 0 ≤ y := mul_nonneg (damp_bounds q n).1.le hd.le
  have hl : 0 ≤ z := hx.trans (mag_low _ _)
  have hu : z ≤ a := mag_high ha hd2 (damp_sq q n d)
  have hpos : 0 < F (n+1) z := h.pos _ hl hu
  have htop : F (n+1) z ≤ F (n+1) a := h.mono _ hl hu le_rfl
  have hnom : 0 < F (n+1) a := hpos.trans_le htop
  have hbot : (1 - a*d^2) * F (n+1) a ≤ F (n+1) z := by
    have hm := moved h (m:=n+1) (k:=0) (d:=d) (y:=y) (by simp) hd2
      (damp_sq q n d)
    simp only [Nat.add_zero, Nat.cast_zero, sub_zero] at hm
    exact hm
  have hquart : F (n+2) (n+2 : ℕ) ≤ 4 * F (n+1) z := by
    change a*d^2 ≤ 1/2 at hd3
    have hprev : F (n+2) (n+2 : ℕ) ≤ 2 * F (n+1) a := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, a, add_assoc, one_add_one_eq_two]
        using previous_half h (n+1)
    linarith only [hprev, hbot, mul_le_mul_of_nonneg_right hd3 hnom.le]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add] at hs
  refine ⟨x * share F (n+1) x y, y * share F (n+1) x y, mirror hs, ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg hx (div_nonneg hpos.le (by positivity))
  · unfold share intercept
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (show x ≤ a from sub_le_self _ (sq_nonneg _)) htop hpos.le (by positivity))
      (by positivity)
  · exact mul_nonneg hy (div_nonneg hpos.le (by positivity))
  · intro hq
    have hr : (1/2 : ℝ)^B * d ≤ y := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hq) hd.le
    change (1/2 : ℝ)^B * d * F (n+2) (n+2 : ℕ) / (8*((n:ℝ)+2)) ≤
      y * (F (n+1) z / (a+1)) / 2
    have ha' : a + 1 = (n:ℝ)+2 := by unfold a; push_cast; ring
    rw [ha']
    have hp := mul_le_mul_of_nonneg_left hquart (mul_nonneg (show (0:ℝ) ≤ (1/2)^B by positivity) hd.le)
    have ht := mul_le_mul_of_nonneg_right hr hpos.le
    field_simp
    linarith only [hp,ht]

end
end Split
