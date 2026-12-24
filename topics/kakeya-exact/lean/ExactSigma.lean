import ExactResolution
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-!
# Non-σ-finiteness for summable planar Kakeya weights

Dampen the gauge by the square roots of the weight tails. The new gauge
still has summable weights, yet every set of finite original cost becomes
null. We work directly with the countable covers in ExactQuestion.
-/

noncomputable section
open Filter Topology
namespace ExactGauge

/-- The square roots of the tails, capped at one, tend to zero slowly enough
that division by them preserves summability. -/
theorem slowFactor (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) (hs : Summable w) :
    ∃ e : ℕ → ℝ, (∀ j, 0 < e j) ∧ (∀ j, e j ≤ 1) ∧ Antitone e ∧
      Tendsto e atTop (𝓝 0) ∧ Summable (fun j => w j / e j) := by
  let r (j : ℕ) := ∑' i, w (i + j)
  have hr (j : ℕ) : 0 < r j :=
    ((summable_nat_add_iff j).2 hs).tsum_pos (fun i => (hw (i + j)).le) 0 (hw _)
  have step (j : ℕ) : r j = w j + r (j + 1) := by
    simpa only [r, Nat.zero_add, Nat.add_assoc, Nat.add_comm 1] using
      ((summable_nat_add_iff j).2 hs).tsum_eq_zero_add
  let a (j : ℕ) := Real.sqrt (r j)
  have ha (j : ℕ) : 0 < a j := Real.sqrt_pos.2 (hr j)
  have hsq (j : ℕ) : a j ^ 2 = r j := Real.sq_sqrt (hr j).le
  have hmono : Antitone a := by
    refine antitone_nat_of_succ_le fun j => Real.sqrt_le_sqrt ?_
    linarith only [hw j, step j]
  have hlim : Tendsto a atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (tendsto_sum_nat_add w).sqrt
  let e (j : ℕ) := min 1 (a j)
  have he (j : ℕ) : 0 < e j := lt_min one_pos (ha j)
  refine ⟨e, he, fun j => min_le_left _ _, fun _ _ hij => min_le_min_left 1 (hmono hij), ?_, ?_⟩
  · simpa only [min_eq_right zero_le_one] using (tendsto_const_nhds (x := (1 : ℝ))).min hlim
  -- The successive differences telescope to the first square root.
  have hdiff : Summable (fun j => a j - a (j + 1)) := by
    refine ⟨a 0, (hasSum_iff_tendsto_nat_of_nonneg
      (fun j => sub_nonneg.mpr (hmono (Nat.le_succ j))) _).2 ?_⟩
    simpa only [Finset.sum_range_sub', sub_zero] using hlim.const_sub (a 0)
  refine Summable.of_nonneg_of_le (fun j => (div_pos (hw j) (he j)).le) ?_
    (hs.add (hdiff.mul_left 2))
  intro j
  have hdiv : w j / a j ≤ 2 * (a j - a (j + 1)) := by
    apply (div_le_iff₀ (ha j)).2
    linarith only [step j, hsq j, hsq (j + 1), sq_nonneg (a j - a (j + 1))]
  change w j / min 1 (a j) ≤ w j + 2 * (a j - a (j + 1))
  rcases le_total 1 (a j) with h | h
  · rw [min_eq_left h, div_one]
    linarith only [hmono (Nat.le_succ j)]
  · rw [min_eq_right h]
    exact hdiv.trans (le_add_of_nonneg_left (hw j).le)

private theorem reaches {d : ℝ} (hd : 0 < d) : ∃ n, bot n ≤ d := by
  obtain ⟨n, hn⟩ := top_small d hd
  exact ⟨n, by rw [← top_succ]; exact (top_anti (Nat.le_succ n)).trans hn.le⟩

/-- The first eligible lower endpoint gives the larger multiplier at a shared endpoint. -/
private def stepFactor (e : ℕ → ℝ) (d : ℝ) : ℝ :=
  if hd : 0 < d then e (Nat.find (reaches hd)) else 0

private theorem stepGauge (e : ℕ → ℝ) (he : ∀ i, 0 < e i) (ha : Antitone e)
    (ht : Tendsto e atTop (𝓝 0)) :
    stepFactor e 0 = 0 ∧ MonotoneOn (stepFactor e) (Set.Ici 0) ∧
    ∀ d : ℝ, 0 ≤ d → ContinuousWithinAt (stepFactor e) (Set.Ici d) d := by
  have zero : stepFactor e 0 = 0 := by simp [stepFactor]
  refine ⟨zero, ?_, ?_⟩
  · intro x _ y _ hxy
    unfold stepFactor
    split_ifs with hx hy hy
    · exact ha (Nat.find_min' (reaches hy) ((Nat.find_spec (reaches hx)).trans hxy))
    · exact (hy (hx.trans_le hxy)).elim
    · exact (he _).le
    · exact le_rfl
  intro d hd
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  rcases hd.eq_or_lt with rfl | hp
  · obtain ⟨n, hn⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht ε hε)
    refine ⟨top n, top_pos _, ?_⟩
    intro x hx hdist
    rw [zero]
    rcases (Set.mem_Ici.mp hx).eq_or_lt with rfl | h
    · simpa [zero] using hε
    rw [Real.dist_eq, sub_zero, abs_of_pos h] at hdist
    rw [stepFactor, dite_eq_left h]
    apply hn
    by_contra! hlt
    have hle := top_anti (Nat.succ_le_of_lt hlt)
    rw [top_succ] at hle
    exact hdist.not_ge (hle.trans (Nat.find_spec (reaches h)))
  · let j := Nat.find (reaches hp)
    obtain ⟨δ, hδ, stable⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i < j, d + δ ≤ bot i := by
      by_cases hj : j = 0
      · exact ⟨1, one_pos, by intro i hi; omega⟩
      have hlt : d < bot (j-1) :=
        lt_of_not_ge (Nat.find_min (reaches hp) (show j-1 < j by omega))
      refine ⟨bot (j-1)-d, sub_pos.mpr hlt, ?_⟩
      intro i hi
      rw [add_sub_cancel, ← top_succ, ← top_succ]
      exact top_anti (by omega)
    refine ⟨δ, hδ, ?_⟩
    intro x hx hdist
    have hdx := Set.mem_Ici.mp hx
    have h := hp.trans_le hdx
    have hj : Nat.find (reaches h) = j := by
      apply le_antisymm (Nat.find_min' (reaches h) ((Nat.find_spec (reaches hp)).trans hdx))
      by_contra! hlt
      have hle := (stable _ hlt).trans (Nat.find_spec (reaches h))
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hdx)] at hdist
      linarith
    rw [stepFactor, dite_eq_left h, stepFactor, dite_eq_left hp, hj, dist_self]
    exact hε

private theorem weight_bound {h : ℝ → ℝ} (hn : ∀ d, 0 ≤ d → 0 ≤ h d)
    {e : ℕ → ℝ} (he : ∀ i, 0 < e i) (hb : ∀ i, e i ≤ 1) (ha : Antitone e) (j : ℕ) :
    weight (fun d => h d * stepFactor e d) j ≤ weight h j / e j := by
  have band : bot j ≤ top j := by rw [← top_succ]; exact top_anti (Nat.le_succ _)
  refine csSup_le ⟨_, bot j, ⟨le_rfl, band⟩, rfl⟩ ?_
  rintro _ ⟨d, hd, rfl⟩
  have dp := (bot_pos j).trans_le hd.1
  have es : e j ≤ stepFactor e d := by
    rw [stepFactor, dite_eq_left dp]
    exact ha (Nat.find_min' (reaches dp) hd.1)
  have ep := (he j).trans_le es
  have ej := he j
  have hp := hn d dp.le
  have D := depth_pos j
  have up : ratio h j d ≤ weight h j := by
    refine le_csSup ⟨1, ?_⟩ ⟨d, hd, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    have tp := (bot_pos j).trans_le ht.1
    have hp' := hn t tp.le
    unfold ratio
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hp')
  apply le_trans _ (div_le_div_of_nonneg_right up ej.le)
  unfold ratio
  rw [← div_mul_eq_div_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left (hb j) (show 0 ≤ (depth j : ℝ) * d^2 by positivity),
    mul_le_mul_of_nonneg_left es hp]

/-- A factor tending to zero at zero makes a uniform finite cost arbitrarily small. -/
theorem finiteToNull (s : Set (ℝ × ℝ)) (h e : ℝ → ℝ) (hn : ∀ d, 0 ≤ d → 0 ≤ h d)
    (he : ContinuousWithinAt e (Set.Ici 0) 0) (he0 : e 0 = 0) (hf : FiniteCost s h) :
    NullCost s (fun d => h d * e d) := by
  intro δ ε hδ hε
  obtain ⟨C, hC⟩ := hf
  have hM : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hq := div_pos hε hM
  obtain ⟨r, hr, hc⟩ := Metric.continuousWithinAt_iff.mp he _ hq
  obtain ⟨ι, hi, U, d, hd, hdiam, hcov, hcost⟩ := hC (min δ r) (lt_min hδ hr)
  refine ⟨ι, hi, U, d, fun i => ⟨(hd i).1, (lt_min_iff.mp (hd i).2).1⟩, hdiam, hcov, ?_⟩
  intro t
  calc
    _ ≤ ∑ i ∈ t, h (d i) * (ε / max C 1) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hn _ (hd i).1)
      have hdist : dist (d i) 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd i).1]
        exact (lt_min_iff.mp (hd i).2).2
      have hb := hc (Set.mem_Ici.mpr (hd i).1) hdist
      rw [he0, Real.dist_eq, sub_zero] at hb
      exact (le_abs_self _).trans hb.le
    _ = (∑ i ∈ t, h (d i)) * (ε / max C 1) := (Finset.sum_mul ..).symm
    _ ≤ max C 1 * (ε / max C 1) :=
      mul_le_mul_of_nonneg_right ((hcost t).trans (le_max_left _ _)) hq.le
    _ = ε := mul_div_cancel₀ _ hM.ne'

/-- Combine the countable covers and split each finite subsum by its first index. -/
theorem unionNull (s : Set (ℝ × ℝ)) (f : ℝ → ℝ) (E : ℕ → Set (ℝ × ℝ))
    (cov : ∀ x ∈ s, ∃ n, x ∈ E n) (hu : ∀ n, NullCost (E n) f) : NullCost s f := by
  classical
  intro δ ε hδ hε
  have hcover (n : ℕ) : CoverCost (E n) f δ (ε / 2 * (1 / 2 : ℝ) ^ n) :=
    hu n δ _ hδ (by positivity)
  unfold CoverCost at hcover
  choose ι hi U d hd hdiam hcov hcost using hcover
  refine ⟨Σ n, ι n, inferInstance, fun i => U i.1 i.2, fun i => d i.1 i.2,
    fun i => hd i.1 i.2, fun i => hdiam i.1 i.2, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := cov x hx
    obtain ⟨i, hi'⟩ := hcov n x hn
    exact ⟨⟨n, i⟩, hi'⟩
  · intro t
    let fiber (n : ℕ) := t.preimage (Sigma.mk n) sigma_mk_injective.injOn
    have split : (t.image Sigma.fst).sigma fiber = t := by
      ext i
      simp only [Finset.mem_sigma, fiber, Finset.mem_preimage]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_image_of_mem Sigma.fst h, h⟩⟩
    have hsum := summable_geometric_two.sum_le_tsum (t.image Sigma.fst)
      (by intros; positivity)
    rw [tsum_geometric_two] at hsum
    rw [← split, Finset.sum_sigma]
    calc
      _ ≤ ∑ n ∈ t.image Sigma.fst, ε / 2 * (1 / 2 : ℝ) ^ n :=
        Finset.sum_le_sum fun n _ => hcost n (fiber n)
      _ ≤ ε / 2 * 2 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsum (half_pos hε).le
      _ = ε := div_mul_cancel₀ _ two_ne_zero

/-- A countable cover by sets of finite Hausdorff cost. No regularity
assumption is imposed on the covering sets. -/
def SigmaFiniteCost (s : Set (ℝ × ℝ)) (h : ℝ → ℝ) : Prop :=
  ∃ E : ℕ → Set (ℝ × ℝ), (∀ x ∈ s, ∃ n, x ∈ E n) ∧ ∀ n, FiniteCost (E n) h

/-- The convergence alternative excludes even countably many finite pieces. -/
def SigmaClaim : Prop :=
  ∀ h : ℝ → ℝ, Gauge h → Summable (weight h) →
    ∀ s, Kakeya s → ¬ SigmaFiniteCost s h

theorem noSigmaFinite : SigmaClaim := by
  rintro h hg hs s hk ⟨E, cover, fin⟩
  have nonneg {f : ℝ → ℝ} (g : Gauge f) (d : ℝ) (hd : 0 ≤ d) : 0 ≤ f d :=
    g.1 ▸ g.2.1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hd) hd
  have hn := nonneg hg
  obtain ⟨e, he, hb, ha, ht, hw⟩ := slowFactor _ (weight_pos hn) hs
  have eg : Gauge (stepFactor e) := stepGauge e he ha ht
  let k := fun d => h d * stepFactor e d
  have kg : Gauge k := by
    refine ⟨by simp [k, hg.1], ?_, fun d hd => (hg.2.2 d hd).mul (eg.2.2 d hd)⟩
    intro x hx y hy hxy
    exact mul_le_mul (hg.2.1 hx hy hxy) (eg.2.1 hx hy hxy)
      (nonneg eg x hx) (hn y hy)
  have ks : Summable (weight k) := Summable.of_nonneg_of_le
    (fun j => (weight_pos (nonneg kg) j).le) (weight_bound hn he hb ha) hw
  have zero : NullCost s k := unionNull s k E cover fun n =>
    finiteToNull _ _ _ hn (eg.2.2 0 le_rfl) eg.1 (fin n)
  exact (classification k kg).1 ks s hk ⟨1, fun δ hd => zero δ 1 hd one_pos⟩

#print axioms noSigmaFinite

end ExactGauge
