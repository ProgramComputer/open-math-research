import BVariants
import BResolution

/-!
# Checking the target requests in the two alternative runs

At 2455 the first five prefix withdrawals lie between zero and the
capacity. Thus every subinterval withdraws at most the capacity, and
the first slot already attains it.
-/

noncomputable section
namespace Shaving.Variant
open Finset

private lemma prefix_step (p : Data) (i : ℕ) (u : ℝ) :
    total p 0 (i+1) u = total p 0 i u + debit (p.r i) (p.d i - u) :=
  inc_top _ (Nat.zero_le _)

private lemma prefix_zero (p : Data) (u : ℝ) : total p 0 0 u = 0 := by
  simp [total]

private lemma prefix_diff (p : Data) (s t : ℕ) (h : s ≤ t) (u : ℝ) :
    total p 0 t u = total p 0 s u + total p s t u := by
  induction t, h using Nat.le_induction with
  | base => simp [total]
  | @succ t st ih =>
    rw [prefix_step, ih, add_assoc]
    unfold total
    rw [inc_top _ st]

private lemma six_totals {t : ℕ} (h : t ≤ 5) :
    0 ≤ total six 0 t 2455 ∧ total six 0 t 2455 ≤ six.B := by
  have casesT : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  rcases casesT with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [prefix_step, prefix_zero, six, debit]

private lemma six_worst {i : ℕ} (hi : i < 5) : worst six i = 2455 := by
  have hi' : i+1 ≤ six.n := by change i+1 ≤ 6; omega
  apply le_antisymm
  · apply worst_le
    intro s t h ht
    apply ga_le six h (ht.trans hi')
    have h5 : t ≤ 5 := by omega
    linarith only [(six_totals (h.le.trans h5)).1, (six_totals h5).2,
      prefix_diff six s t h.le 2455]
  · have first : (2455 : ℝ) = ga six 0 1 := by
      apply (harmonic_guarantee.1 six 0 1 (by decide) (by decide) _).mp
      norm_num [prefix_step, prefix_zero, six, debit]
    unfold worst
    refine le_csSup ⟨six.D, ?_⟩ ⟨0, 1, by decide, by omega, first⟩
    rintro _ ⟨s,t,h,ht,rfl⟩
    exact ga_le six h (ht.trans hi') (total_D six (ht.trans hi'))

/-- Prefix averages used before the shortage. -/
def sixAverage : ℕ → ℝ
  | 1 => 2455
  | 2 => 24555/11
  | 3 => 2455
  | 4 => 25910/11
  | _ => 2455

private lemma six_ga {i : ℕ} (hi : i < 5) :
    ga six 0 (i+1) = sixAverage (i+1) := by
  symm
  apply (harmonic_guarantee.1 six 0 (i+1) (by omega)
    (by change i+1 ≤ 6; omega) _).mp
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases casesI with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [prefix_step, prefix_zero, six, debit, sixAverage]

/-- Gross caps bind in slots 1 and 3 (zero-based). The two rules
therefore give the same purchases despite having different targets. -/
def sixTarget (a : Rule) (i : ℕ) : ℝ :=
  match a with
  | .allIntervals => 2600
  | .sinceFull => 2700 - (2700 - sixAverage (i+1)) / (49/20)

lemma six_target (a : Rule) {i : ℕ} (hi : i < 5) :
    target six a 0 i = sixTarget a i := by
  cases a
  · rw [target, six_worst hi]
    norm_num [sixTarget, six, harmonic, sum_range_succ]
  · rw [target, six_ga hi]
    norm_num [sixTarget, six, harmonic, sum_range_succ]

lemma three_first : target three .sinceFull 0 0 = 34/11 := by
  have first : (-1 : ℝ) = ga three 0 1 := by
    apply (harmonic_guarantee.1 three 0 1 (by decide) (by decide) _).mp
    norm_num [prefix_step, prefix_zero, three, debit]
  rw [target, ← first]
  norm_num [three, harmonic, sum_range_succ]

lemma three_second : target three .sinceFull 0 1 = 6 := by
  have pair : (13/3 : ℝ) = ga three 0 2 := by
    apply (harmonic_guarantee.1 three 0 2 (by decide) (by decide) _).mp
    norm_num [prefix_step, prefix_zero, three, debit]
  rw [target, ← pair]
  norm_num [three, harmonic, sum_range_succ]

/-- With an empty battery and peak demand, the shortage correction
buys the entire peak, independently of the reset convention. -/
lemma empty_peak (v : Variant) (p : Data) (a : Rule) {i s : ℕ} (hi : i < p.n)
    (hs : s ≤ i) (hp : p.d i = p.D) :
    request v p a false i 0 s = p.D := by
  have nonneg {k : ℕ} (hk : 0 < k) : 0 ≤ harmonic k :=
    zero_le_one.trans (harm_pos hk)
  have ht : target p a s i ≤ p.D := by
    cases a
    · apply sub_le_self
      apply div_nonneg _ (nonneg (by omega))
      apply sub_nonneg.mpr
      exact worst_le p i fun _ _ h k => ga_le p h (k.trans hi) (total_D p (k.trans hi))
    · apply sub_le_self
      apply div_nonneg _ (nonneg (by omega))
      exact sub_nonneg.mpr (ga_le p (Nat.lt_succ_of_le hs) hi (total_D p hi))
  unfold request
  simp only [floorAt, Bool.false_eq_true, ite_false, hp, sub_zero]
  exact max_eq_left ((min_le_left _ _).trans ht)

end Shaving.Variant
