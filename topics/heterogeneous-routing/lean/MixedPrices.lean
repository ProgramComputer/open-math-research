import MixedBase

open Finset
noncomputable section
namespace Mixed
variable {k n : ℕ} {f g : Fin n → ℝ → ℝ} {X : Fin k → Fin n → ℝ}

def avg (k : ℕ) (f g : Fin n → ℝ → ℝ) (i : Fin n) (x : ℝ) :=
  f i x + x / k * g i x

def social (f g : Fin n → ℝ → ℝ) (i : Fin n) (x : ℝ) :=
  f i x + x * g i x

lemma load_nn (hx : ∀ u i, 0 ≤ X u i) (i : Fin n) : 0 ≤ load X i :=
  sum_nonneg fun u _ => hx u i

lemma avg_inc (k : ℕ) (hf : Regular f g) (i : Fin n) :
    StrictMonoOn (avg k f g i) (Set.Ici 0) := by
  intro a ha b hb hab
  exact add_lt_add_of_lt_of_le (hf.inc i ha hb hab)
    (mul_le_mul (div_le_div_of_nonneg_right hab.le (Nat.cast_nonneg _))
      (hf.mono i ha hab.le) (hf.slope i ha) (div_nonneg hb (Nat.cast_nonneg _)))

lemma avg_cont (k : ℕ) (hf : Regular f g) (i : Fin n) :
    ContinuousOn (avg k f g i) (Set.Ici 0) :=
  (show ContinuousOn (f i) (Set.Ici 0) from
    fun t ht => (hf.deriv i t ht).continuousWithinAt).add
    ((continuousOn_id.div_const _).mul (hf.cont i))

lemma mc_order (hf : Regular f g) (hx : ∀ u j, 0 ≤ X u j) (hm : Marginal f g X)
    {i j : Fin n} (hp : f i (load X i) ≤ f j (load X j)) (u : Fin k) :
    mc f g X u i ≤ mc f g X u j := by
  rcases (hx u i).eq_or_lt with hz | h
  · unfold mc
    rw [← hz, zero_mul, add_zero]
    exact hp.trans (le_add_of_nonneg_right (mul_nonneg (hx u j) (hf.slope j (load_nn hx j))))
  exact hm u i j h

lemma mc_sum (hk : 1 ≤ k) (f g : Fin n → ℝ → ℝ) (X : Fin k → Fin n → ℝ) (i : Fin n) :
    (∑ u, mc f g X u i) = (k : ℝ) * avg k f g i (load X i) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [mc, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_mul, avg, load]
  field_simp

lemma avg_order (hk : 1 ≤ k) (hf : Regular f g) (hx : ∀ u j, 0 ≤ X u j)
    (hm : Marginal f g X) {i j : Fin n} (hp : f i (load X i) ≤ f j (load X j)) :
    avg k f g i (load X i) ≤ avg k f g j (load X j) := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by exact_mod_cast hk)
  rw [← mc_sum hk, ← mc_sum hk]
  exact sum_le_sum fun u _ => mc_order hf hx hm hp u

/-- One user on the more expensive link accounts for the price difference.
Every other user's contribution involving the derivative has the correct sign. -/
lemma social_reverse (hf : Regular f g) (hx : ∀ u j, 0 ≤ X u j) (hm : Marginal f g X)
    {i j : Fin n} (hp : f i (load X i) ≤ f j (load X j)) (hj : 0 < load X j) :
    social f g j (load X j) ≤ social f g i (load X i) := by
  obtain ⟨u, hu⟩ : ∃ u, 0 < X u j := by
    by_contra! h
    exact hj.not_ge (sum_nonpos fun a _ => h a)
  have h (a : Fin k) :
      (if a = u then f j (load X j) else 0) + X a j * g j (load X j) ≤
      (if a = u then f i (load X i) else 0) + X a i * g i (load X i) := by
    by_cases e : a = u
    · subst a
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact hm u j i hu
    rw [ite_eq_right e, ite_eq_right e, zero_add, zero_add]
    rcases (hx a j).eq_or_lt with hz | hpos
    · rw [← hz, zero_mul]
      exact mul_nonneg (hx a i) (hf.slope i (load_nn hx i))
    have hh := hm a j i hpos
    unfold mc at hh
    linarith only [hh, hp]
  have hs := sum_le_sum (s := univ) (fun a _ => h a)
  simpa only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_mul, social, load] using hs

end Mixed
