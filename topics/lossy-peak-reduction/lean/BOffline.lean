import BBlock

/-! Every offline comparison applies to all subintervals. -/
noncomputable section
namespace Shaving
open Finset
variable {p : Data} {s t i : ℕ} {z : Bool} {q b : ℕ → ℝ} {R : ℝ}

lemma offline_sum (hf : Feasible p z q b) (hq : ∀ j, j < p.n → q j ≤ R)
    (hs : s ≤ t) (ht : t ≤ p.n) : total p s t R ≤ b s - b t := by
  induction t, hs using Nat.le_induction with
  | base => simp [total]
  | @succ t st ih =>
    have lo : debit (p.r t) (p.d t-R) ≤ debit (p.r t) (p.d t-q t) :=
      (debit_strict (p.eff t ht).1).monotone (sub_le_sub_left (hq t ht) _)
    have h := ih (Nat.le_of_succ_le ht)
    unfold total at h ⊢
    rw [inc_top _ st]
    linarith only [h, lo, (hf.2.2 t ht).2]

lemma offline_ga (hf : Feasible p z q b) (hq : ∀ j, j < p.n → q j ≤ R)
    (hs : s < t) (ht : t ≤ p.n) : ga p s t ≤ R := by
  refine ga_le p hs ht ((offline_sum hf hq hs.le ht).trans ?_)
  exact le_trans (sub_le_self _ (hf.2.1 t ht).1) (hf.2.1 s (hs.le.trans ht)).2

lemma worst_le (p : Data) (i : ℕ)
    (h : ∀ u v, u < v → v ≤ i+1 → ga p u v ≤ R) : worst p i ≤ R := by
  refine csSup_le ⟨ga p i (i+1), i, i+1, Nat.lt_succ_self i, le_rfl, rfl⟩ ?_
  rintro _ ⟨u,v,hu,hv,rfl⟩
  exact h u v hu hv

lemma target_le (hf : Feasible p z q b) (hq : ∀ j, j < p.n → q j ≤ R)
    (a : Rule) (hsi : s ≤ i) (hi : i < p.n) :
    p.D - R ≤ harmonic p.n * (p.D - target p a s i) := by
  let u := match a with
    | Rule.allIntervals => worst p i
    | Rule.sinceFull => ga p s (i+1)
  have h : u ≤ R ∧ u ≤ p.D := by
    cases a with
    | allIntervals =>
      exact ⟨worst_le p i (fun _ _ h t => offline_ga hf hq h (t.trans hi)),
        worst_le p i (fun _ _ h t => ga_le p h (t.trans hi) (total_D p (t.trans hi)))⟩
    | sinceFull =>
      exact ⟨offline_ga hf hq (Nat.lt_succ_of_le hsi) hi,
        ga_le p (Nat.lt_succ_of_le hsi) hi (total_D p hi)⟩
  have hh := denom_bounds p a (Nat.lt_succ_of_le hsi) hi
  have hp : 0 < denom p a s := lt_of_lt_of_le zero_lt_one (hh.1.trans hh.2.1)
  have e : p.D - target p a s i = (p.D-u) / denom p a s := by
    cases a <;> simp [u, target, denom]
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh.2.2
    (div_nonneg (sub_nonneg.mpr h.2) hp.le))
  rw [mul_div_cancel₀ _ hp.ne']
  exact sub_le_sub_left h.1 _

lemma planned_ratio (hf : Feasible p z q b) (hq : ∀ j, j < p.n → q j ≤ R)
    (a : Rule) (hsi : s ≤ i) (hi : i < p.n) :
    p.D - R ≤ harmonic p.n * (p.D - plan p a z s i) := by
  have h := target_le hf hq a hsi hi
  unfold plan floorAt
  split
  next hz =>
    rcases le_total 0 (target p a s i) with ht | ht
    · rw [max_eq_right ht]
      exact h
    rw [max_eq_left ht, sub_zero]
    have hr := (hf.2.2 i hi).1 hz
    have hh := harm_pos (show 0 < p.n by omega)
    exact le_trans (sub_le_self _ (hr.trans (hq i hi))) (le_mul_of_one_le_left p.positive.le hh)
  · exact h

end Shaving
