import BPowerState

/-! Every offline comparison applies to all subintervals. -/
noncomputable section
namespace Shaving.Power
open Finset
variable {p : Device} {s t i : ℕ} {q b : ℕ → ℝ} {R : ℝ}

lemma offline_sum (hf : Admissible p q b) (hq : ∀ j, j < p.n → q j ≤ R)
    (hs : s ≤ t) (ht : t ≤ p.n) : load p s t R ≤ b s - b t := by
  induction t, hs using Nat.le_induction with
  | base => simp [load]
  | @succ t st ih =>
    have lo : p.f t (p.d t-R) ≤ p.f t (p.d t-q t) :=
      increasing (p.law t ht) (sub_le_sub_left (hq t ht) _)
    have h := ih (Nat.le_of_succ_le ht)
    unfold load at h ⊢
    rw [inc_top _ st]
    linarith only [h, lo, (hf.2.2 t ht).2.2]

lemma offline_ga (hf : Admissible p q b) (hq : ∀ j, j < p.n → q j ≤ R)
    (hs : s < t) (ht : t ≤ p.n) : threshold p s t ≤ R := by
  refine threshold_le p hs ht ((offline_sum hf hq hs.le ht).trans ?_)
  exact le_trans (sub_le_self _ (hf.2.1 t ht).1) (hf.2.1 s (hs.le.trans ht)).2

lemma envelope_le (p : Device) (i : ℕ)
    (h : ∀ u v, u < v → v ≤ i+1 → threshold p u v ≤ R) : envelope p i ≤ R := by
  refine csSup_le ⟨threshold p i (i+1), i, i+1, Nat.lt_succ_self i, le_rfl, rfl⟩ ?_
  rintro _ ⟨u,v,hu,hv,rfl⟩
  exact h u v hu hv

lemma target_le (hf : Admissible p q b) (hq : ∀ j, j < p.n → q j ≤ R)
    (a : Rule) (hsi : s ≤ i) (hi : i < p.n) :
    p.D - R ≤ harmonic p.n * (p.D - suggested p a s i) := by
  let u := match a with
    | Rule.allIntervals => envelope p i
    | Rule.sinceFull => threshold p s (i+1)
  have h : u ≤ R ∧ u ≤ p.D := by
    cases a with
    | allIntervals =>
      exact ⟨envelope_le p i (fun _ _ h t => offline_ga hf hq h (t.trans hi)),
        envelope_le p i (fun _ _ h t => threshold_le p h (t.trans hi) (load_D p _ (t.trans hi)))⟩
    | sinceFull =>
      exact ⟨offline_ga hf hq (Nat.lt_succ_of_le hsi) hi,
        threshold_le p (Nat.lt_succ_of_le hsi) hi (load_D p _ hi)⟩
  have hh := denom_bounds p.toData a (Nat.lt_succ_of_le hsi) hi
  have hp : 0 < denom p.toData a s := lt_of_lt_of_le zero_lt_one (hh.1.trans hh.2.1)
  have e : p.D - suggested p a s i = (p.D-u) / denom p.toData a s := by
    cases a <;> simp [u, suggested, denom]
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh.2.2
    (div_nonneg (sub_nonneg.mpr h.2) hp.le))
  rw [mul_div_cancel₀ _ hp.ne']
  exact sub_le_sub_left h.1 _

/-- The two floors on purchases are both lower bounds for every
offline comparison peak. They therefore preserve the guarantee. -/
lemma draw_ratio (hf : Admissible p q b) (hq : ∀ j, j < p.n → q j ≤ R)
    (a : Rule) (hsi : s ≤ i) (hi : i < p.n) :
    p.D - R ≤ harmonic p.n * (p.D - draw p a s i) := by
  let m := max 0 (p.d i - p.limit i)
  have hm : m ≤ R := le_trans
    (max_le (hf.2.2 i hi).1 (by linarith only [(hf.2.2 i hi).2.1])) (hq i hi)
  have hd : m ≤ p.D :=
    max_le p.positive.le ((sub_le_self _ (p.rating i hi)).trans (p.upper i hi))
  have e : draw p a s i = max m (suggested p a s i) := (max_assoc _ _ _).symm
  rw [e]
  rcases le_total m (suggested p a s i) with h | h
  · rw [max_eq_right h]
    exact target_le hf hq a hsi hi
  rw [max_eq_left h]
  exact (sub_le_sub_left hm p.D).trans
    (le_mul_of_one_le_left (sub_nonneg.mpr hd) (harm_pos (by omega)))

theorem power_guarantee : PowerGuarantee := by
  refine ⟨cap_supported, fun p a => ⟨?_,?_⟩⟩
  · refine ⟨rfl, fun i hi => level_in_range p a hi, fun i hi => ?_⟩
    have h : p.d i - p.limit i ≤ requests p a i :=
      (le_max_left _ _).trans (le_max_right _ _)
    refine ⟨le_max_left _ _, by linarith only [h], ?_⟩
    exact (next_level p a i).trans_le (min_le_right _ _)
  · intro q b R hf hq i hi
    exact draw_ratio hf hq a (balance p a hi.le rfl).1 hi

#print axioms power_guarantee

end Shaving.Power
