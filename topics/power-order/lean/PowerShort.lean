import PowerLists

namespace PowerOrder

/-- Choose the fraction of the comparison allocated to the schedule `i B j`.
The remaining fraction goes to `i j B`. One choice works for every completion
time in the middle block, and it requires no division when the weight of `j` is zero. -/
private lemma short_fraction {p : ℝ} (hp : 0 < p) (i j : Job)
    (hl : Local p i j) (h : i.time ≤ j.time) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ c * j.weight ≤ i.weight ∧
      ∀ s : ℝ, 0 ≤ s →
        c * (s+i.time)^p + (1-c) * (s+i.time+j.time)^p ≤ (s+j.time)^p := by
  rcases le_or_gt j.weight i.weight with hw | hw
  · refine ⟨1, zero_le_one, le_rfl, by simpa using hw, ?_⟩
    intro s hs
    simpa using Real.rpow_le_rpow (add_nonneg hs i.pos.le) (add_le_add_right h s) hp.le
  have hj : 0 < j.weight := lt_of_le_of_lt i.nonneg hw
  refine ⟨i.weight / j.weight, div_nonneg i.nonneg hj.le,
    (div_le_one hj).mpr hw.le, (div_mul_cancel₀ _ hj.ne').le, ?_⟩
  intro s hs
  have ha := adjacent p i j hl s hs
  have hd : (s+i.time+j.time)^p - (s+j.time)^p <
      i.weight / j.weight * ((s+i.time+j.time)^p - (s+i.time)^p) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hj, mul_comm _ j.weight]
    exact ha
  linarith only [hd]

/-- Add the per-job comparisons over the middle block. -/
private lemma short_middle {p c : ℝ} (i j : Job)
    (hc : ∀ s : ℝ, 0 ≤ s →
      c * (s+i.time)^p + (1-c) * (s+i.time+j.time)^p ≤ (s+j.time)^p)
    (t : ℝ) (ht : 0 ≤ t) (B : List Job) :
    c * cost p (t+i.time) B + (1-c) * cost p (t+i.time+j.time) B ≤
      cost p (t+j.time) B := by
  induction B generalizing t with
  | nil => simp [cost]
  | cons k B ih =>
    have ht' := add_nonneg ht k.pos.le
    have hk := mul_le_mul_of_nonneg_left (hc (t+k.time) ht') k.nonneg
    simp only [cost, show t+i.time+j.time+k.time = t+k.time+i.time+j.time by ring,
      show t+i.time+k.time = t+k.time+i.time by ring,
      show t+j.time+k.time = t+k.time+j.time by ring]
    linarith only [hk, ih (t+k.time) ht']

/-- If the locally preferred job is no longer than its rival, placing it first
and putting the rival either just after it or last gives a strict improvement
for at least one of these placements. -/
theorem short_first {p : ℝ} (hp : 0 < p) (i j : Job) (hl : Local p i j)
    (h : i.time ≤ j.time) (t : ℝ) (ht : 0 ≤ t) (B : List Job) : Improve p t i j B := by
  obtain ⟨c, hc, hc', hw, hpoint⟩ := short_fraction hp i j hl h
  have hmid := short_middle i j hpoint t ht B
  have hfinish : (t+i.time+j.time)^p ≤ (t+span B+i.time+j.time)^p :=
    Real.rpow_le_rpow (add_nonneg (add_nonneg ht i.pos.le) j.pos.le)
      (by linarith only [span_nonneg B]) hp.le
  have hblend : c * cost p t (i :: (B ++ [j])) + (1-c) * cost p t (i :: j :: B) <
      cost p t (j :: (B ++ [i])) := by
    rw [swap_cost, old_cost, cost, cost]
    linarith only [hmid, adjacent p i j hl t ht,
      mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hfinish)]
  by_cases hs : cost p t (i :: (B ++ [j])) < cost p t (j :: (B ++ [i]))
  · exact ⟨_, perm_swap i j B, hs⟩
  refine ⟨_, perm_front i j B, ?_⟩
  by_contra! hf
  linarith only [hblend, mul_le_mul_of_nonneg_left (le_of_not_gt hs) hc,
    mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hc')]

end PowerOrder
