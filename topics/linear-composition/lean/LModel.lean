import LDots

/-!
The first-order lower bound supplies a supporting vector everywhere.
The Lipschitz condition then bounds the remainder, even without assuming
differentiability. Successive bisection gives the sharp upper model.
-/

namespace Composition

variable {n : ℕ} {μ : ℝ} {g : V n → ℝ} {G : V n → V n}

private lemma support (H : Model μ g G) (hμ : 0 ≤ μ) (x y : V n) :
    g x + dot (G x) (y-x) ≤ g y :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg hμ (by norm_num)) (snn _))) (H.1 x y)

private lemma approx (H : Model μ g G) (hμ : 0 ≤ μ) (k : ℕ) (x v : V n) :
    2 * (g (x+v) - g x - dot (G x) v) ≤ (1 + (1/2:ℝ)^k) * sq v := by
  induction k generalizing x v with
  | zero =>
    have h1 := support H hμ (x+v) x
    have h2 := H.2 (x+v) x
    rw [add_sub_cancel_left] at h2
    have h3 := dot_bound _ _ h2
    simp only [sd, ad, ds, pow_zero] at h1 h3 ⊢
    linarith
  | succ k ih =>
    let w := (1/2:ℝ) • v
    have he : x+w+w = x+v := by
      rw [add_assoc, show w + w = v from by
        unfold w
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring]
    have h1 := ih x w
    have h2 := ih (x+w) w
    rw [he] at h2
    have h3 := H.2 (x+w) x
    rw [add_sub_cancel_left] at h3
    have h4 := dot_bound _ _ h3
    rw [ds] at h4
    have hw : sq w = (1/2:ℝ) * (1/2) * sq v := by
      unfold w sq
      rw [dm, md, mul_assoc]
    rw [hw] at h1 h2 h4
    have hv : dot (G x) w = (1/2) * dot (G x) v := md _ _ _
    rw [hv] at h1 h4
    rw [pow_succ]
    linarith

lemma upper (H : Model μ g G) (hμ : 0 ≤ μ) (x v : V n) :
    2 * (g (x+v) - g x - dot (G x) v) ≤ sq v := by
  by_contra! h
  have hs : 0 < sq v := by
    by_contra! h'
    rw [sz h', add_zero, zd, sq, dz] at h
    linarith
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (div_pos (sub_pos.mpr h) hs) (show (1/2:ℝ) < 1 by norm_num)
  have hl := (lt_div_iff₀ hs).mp hk
  linarith [approx H hμ k x v]

lemma remainder (H : Model μ g G) (hμ : 0 ≤ μ) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y v, sq v ≤ δ^2 →
      (g (y+v) - g y - dot (G y) v)^2 ≤ ε^2 * sq v := by
  refine ⟨ε,he,?_⟩
  intro y v hv
  have h := support H hμ y (y+v)
  rw [add_sub_cancel_left] at h
  have h1 := upper H hμ y v
  rw [pow_two]
  exact mul_le_mul (by linarith [snn v]) (by linarith [snn v]) (by linarith) (sq_nonneg _)

end Composition
