import KtWitness
import KtLosses

/-! The reversal phase. The vertical component need not vanish. It can
only help the bound once both nodes have switched to the same linear loss. -/
namespace Split
noncomputable section

lemma mag_high {a d y : ℝ} (ha : 1 ≤ a) (hd : d^2 ≤ 1/2) (hy : y^2 ≤ d^2) :
    magnitude (a-d^2) y ≤ a := by
  unfold magnitude length
  dsimp
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by linarith, by nlinarith only [hy, mul_nonneg (sq_nonneg d) (show 0 ≤ 2*a - 1 - d^2 by linarith)]⟩

lemma moved {F : K} (h : Rules F) {m k : ℕ} {d y : ℝ}
    (hk : 1 ≤ (m:ℝ)-k) (hd : d^2 ≤ 1/2) (hy : y^2 ≤ d^2) :
    (1 - m*d^2) * F (m+k) ((m:ℝ)-k) ≤
      F (m+k) (magnitude ((m:ℝ)-k-d^2) y) := by
  apply (h.shift m k (sq_nonneg d) hd).trans
  apply h.mono _ (by linarith) (mag_low _ _)
  apply (mag_high hk hd hy).trans
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma transport {a m e A B : ℝ}
    (ha : 1 ≤ a) (hm : 0 ≤ m) (he : 0 ≤ e) (hs : (m+1)*e ≤ 1)
    (hA : 0 ≤ A) (hB : (1-m*e)*A ≤ B) :
    (1-(m+1)*e) * (a*A) ≤ (a-e)*B := by
  have hme := mul_nonneg hm he
  have h₁ : 0 ≤ a - e := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left hB h₁)
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hA
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) he, mul_nonneg hme he]

private lemma cost_reverse {F : K} (h : Rules F) {m k : ℕ} {d y : ℝ}
    (hk : k < m) (hd : d^2 ≤ 1/2) (hs : ((m:ℝ)+1)*d^2 ≤ 1) (hy : y^2 ≤ d^2) :
    (1 - ((m:ℝ)+1)*d^2) * (F (m+k) ((m:ℝ)-k) - F (m+(k+1)) ((m:ℝ)-(k+1))) ≤
    ((m:ℝ)-k-d^2) * share F (m+k) ((m:ℝ)-k-d^2) y := by
  have ha : 1 ≤ (m:ℝ)-k := by
    have : (k:ℝ)+1 ≤ m := by exact_mod_cast hk
    linarith
  have hb : (m:ℝ)-k ≤ (↑(m+k):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [← Nat.add_assoc, show (m:ℝ)-(k+1) = (m:ℝ)-k-1 by ring,
    h.down (m+k) _ (by linarith) hb, sub_sub_cancel]
  unfold share
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (transport ha (by positivity) (sq_nonneg d) hs
      (h.pos _ (by linarith) hb).le (moved h ha hd hy)) (by positivity)

lemma damp_sq (q : ℕ → ℕ) (i : ℕ) (y : ℝ) : (damp q i * y)^2 ≤ y^2 := by
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀
    (damp_bounds q i).1.le (damp_bounds q i).2)

private lemma tail_state {q : ℕ → ℕ} {n : ℕ} {d : ℝ}
    (init : state q (signal n d) (n+1) = symm ((n:ℝ)+1-d^2) (damp q n * d))
    (k : ℕ) : ∃ y : ℝ, y^2 ≤ d^2 ∧ state q (signal n d) (n+2+k) =
      symm ((↑(n+2) : ℝ)-k-d^2) y := by
  induction k with
  | zero =>
    refine ⟨_, (damp_sq q (n+1) _).trans (damp_sq q n d), ?_⟩
    rw [Nat.add_zero, state, init,
      show signal n d (n+1) = symm (-1) 0 by simp [signal],
      symm_sub, mix_symm, sub_zero]
    push_cast
    congr 1
    ring
  | succ k ih =>
    obtain ⟨y,hy,hz⟩ := ih
    refine ⟨_, (damp_sq q (n+2+k) y).trans hy, ?_⟩
    rw [← Nat.add_assoc, state, hz,
      show signal n d (n+2+k) = symm 1 0 by
        simp only [signal, ite_eq_right (show ¬n+2+k < n by omega),
          ite_eq_right (show ¬n+2+k = n by omega), ite_eq_right (show ¬n+2+k = n+1 by omega)],
      symm_sub, mix_symm, sub_zero]
    push_cast
    congr 1
    ring

theorem reverse_gain {F : K} (h : Rules F) {q : ℕ → ℕ} {n : ℕ} {d : ℝ}
    (init : state q (signal n d) (n+1) = symm ((n:ℝ)+1-d^2) (damp q n * d))
    (hd : d^2 ≤ 1/2) (hs : ((↑(n+2):ℝ)+1)*d^2 ≤ 1) (X : ℝ)
    (k : ℕ) (hk : k ≤ n+2) :
    regret F q (attack n d X) (signal n d) (n+2) +
      (1-((↑(n+2):ℝ)+1)*d^2)*(F (n+2) (n+2 : ℕ) -
        F (n+2+k) ((↑(n+2):ℝ)-k)) ≤
    regret F q (attack n d X) (signal n d) (n+2+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨y,hy,hz⟩ := tail_state init k
    have hstep := cost_reverse h (show k < n+2 from hk) hd hs hy
    have hl : attack n d X (n+2+k) = (line 1 0,line 1 0) := by
      simp only [attack, ite_eq_right (show ¬n+2+k < n by omega),
        ite_eq_right (show ¬n+2+k = n by omega), ite_eq_right (show ¬n+2+k = n+1 by omega)]
    specialize ih (by omega)
    simp only [regret] at ih ⊢
    rw [← Nat.add_assoc (n+2) k 1, Finset.sum_range_succ _ (n+2+k), hl, mirror hz]
    have hc (a b : ℝ) : cost (line 1 0, line 1 0) (symm a b) = a := by
      simp only [cost, line, symm, Prod.fst_zero, Prod.snd_zero]
      ring
    rw [hc]
    rw [← Nat.add_assoc (n+2) k 1] at hstep
    push_cast at hstep ⊢
    push_cast at ih
    linarith only [ih,hstep]
end
end Split
