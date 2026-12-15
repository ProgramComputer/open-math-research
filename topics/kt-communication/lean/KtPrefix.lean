import KtWitness
import KtLosses

/-! Legality of the entire stream and the initial segment up to the split. -/
namespace Split

theorem legal_attack (F : K) (q : ℕ → ℕ) (n : ℕ) {d X Y : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hy : 0 ≤ Y)
    (hp : play F q (signal n d) (n+1) = symm X Y) :
    Legal F q (attack n d X) (signal n d) := by
  intro i
  by_cases hi : i < n
  · simp only [attack, signal, ite_eq_left hi, symm, neg_zero]
    exact ⟨line_valid (by norm_num) _, line_valid (by norm_num) _⟩
  by_cases he : i = n
  · have hd₂ : d^2 ≤ 1 := by nlinarith
    have hs : (-(1-d^2))^2 + d^2 ≤ 1 := by
      linarith only [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hd₂)]
    simp only [attack, signal, ite_eq_right hi, ite_eq_left he, symm, neg_neg]
    exact ⟨line_valid (by rw [neg_sq d]; exact hs) _, line_valid hs _⟩
  by_cases hk : i = n+1
  · subst i
    rw [hp]
    simp only [attack, signal, ite_eq_right hi, ite_eq_right he, ite_true, symm, neg_zero]
    exact ⟨kink_valid (by norm_num) (by linarith), kink_valid (by norm_num) (by linarith)⟩
  · simp only [attack, signal, ite_eq_right hi, ite_eq_right he, ite_eq_right hk, symm, neg_zero]
    exact ⟨line_valid (by norm_num) _, line_valid (by norm_num) _⟩

private theorem before_state (q : ℕ → ℕ) (n : ℕ) (d : ℝ) {i : ℕ} (hi : i ≤ n) :
    state q (signal n d) i = symm i 0 := by
  induction i with
  | zero => simp [state, symm]; rfl
  | succ i ih =>
    have hlt : i < n := hi
    have hg : signal n d i = symm (-1) 0 := by simp [signal, hlt]
    rw [state, ih hlt.le, hg, symm_sub, mix_symm]
    simp

theorem prefix_state (q : ℕ → ℕ) (n : ℕ) (d : ℝ) :
    state q (signal n d) (n+1) = symm ((n:ℝ)+1-d^2) (damp q n * d) := by
  have hg : signal n d n = symm (-(1-d^2)) (-d) := by simp [signal]
  rw [state, before_state q n d le_rfl, hg, symm_sub, mix_symm,
    show (n:ℝ) - -(1-d^2) = n+1-d^2 by ring, zero_sub, neg_neg]
  rfl

private theorem before_play (F : K) (q : ℕ → ℕ) (n : ℕ) (d : ℝ) {i : ℕ} (hi : i ≤ n) :
    play F q (signal n d) i = symm (i * F i i / (i+1:ℝ)) 0 := by
  rw [mirror (before_state q n d hi), share, mag_zero (Nat.cast_nonneg i), zero_mul,
    ← mul_div_assoc]

private theorem axis_cost (a b c x : ℝ) :
    cost (line a b, line a c) (symm x 0) = a*x := by
  simp only [cost, line, symm, Prod.fst_zero, Prod.snd_zero]
  ring

private theorem before_regret {F : K} (h : Rules F) (q : ℕ → ℕ) (n : ℕ)
    (d X : ℝ) {i : ℕ} (hi : i ≤ n) :
    regret F q (attack n d X) (signal n d) i = 1 - F i i := by
  induction i with
  | zero => simp [regret, h.one]
  | succ i ih =>
    have hlt : i < n := hi
    have hl : attack n d X i = (line (-1) 0, line (-1) 0) := by simp [attack, hlt]
    rw [regret, Finset.sum_range_succ, ← regret, ih hlt.le, hl, before_play F q n d hlt.le,
      axis_cost, Nat.cast_succ, h.up i i (Nat.cast_nonneg i) le_rfl]
    ring

/-- The split costs exactly -(1-d²) times the common bet. Its excess over
the cost of one more identical round is nonnegative for every real d. -/
theorem prefix_bound {F : K} (h : Rules F) (q : ℕ → ℕ) (n : ℕ) (d X : ℝ) :
    1 - F (n+1) ((n:ℝ)+1) ≤ regret F q (attack n d X) (signal n d) (n+1) := by
  have hl : attack n d X n = (line (-(1-d^2)) (-d), line (-(1-d^2)) d) := by
    simp [attack]
  rw [regret, Finset.sum_range_succ, ← regret, before_regret h q n d X le_rfl, hl,
    before_play F q n d le_rfl, axis_cost, h.up n n (Nat.cast_nonneg n) le_rfl]
  have hf := h.pos n (Nat.cast_nonneg n) le_rfl
  linarith only [show 0 ≤ d^2 * (n * F n n / (n+1:ℝ)) by positivity]

end Split
