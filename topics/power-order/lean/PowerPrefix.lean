import PowerLists
import PowerConvex

/-! In the convex case compare each prefix with the same prefix before j.
A decreasing multiplier transfers all such comparisons to job i. -/

noncomputable section
namespace PowerOrder

private def gain (p t : ℝ) (j : Job) (B : List Job) :=
  j.weight * ((t + span B + j.time)^p - (t+j.time)^p) -
    (cost p (t+j.time) B - cost p t B)

private theorem prefix_nonneg (p t : ℝ) (i j : Job) (B : List Job)
    (h : ¬ Improve p t i j B) (X Y : List Job) (hxy : B = X ++ Y) :
    0 ≤ gain p t j X := by
  subst B
  rw [show ¬Improve p t i j (X ++ Y) ↔
      ∀ S : List Job, S.Perm (j :: ((X ++ Y) ++ [i])) →
      cost p t (j :: ((X ++ Y) ++ [i])) ≤ cost p t S by
        simp only [Improve, not_exists, not_and, not_lt]] at h
  rw [List.append_assoc] at h
  have e := h (X ++ j :: (Y ++ [i])) List.perm_middle
  rw [cost, cost_join, cost_join p t, cost, show t+j.time+span X = t+span X+j.time by ring] at e
  unfold gain
  linarith only [e]

private lemma gain_snoc (p t : ℝ) (j : Job) (B : List Job) (k : Job) :
    gain p t j (B ++ [k]) = gain p t j B +
      j.weight * ((t + span B + k.time + j.time)^p - (t + span B + j.time)^p) -
      k.weight * delta p (t + span B + k.time) j.time := by
  simp only [gain, span_append, span_cons, span_nil, add_zero, cost_join, cost, delta]
  rw [show t+j.time+span B+k.time = t+span B+k.time+j.time by ring,
    show t+(span B+k.time)+j.time = t+span B+k.time+j.time by ring]
  ring

private def factor (p : ℝ) (i j : Job) (s : ℝ) :=
  delta p s i.time / delta p s j.time

private lemma step {p x y : ℝ} (hp : 1 ≤ p) (i j : Job)
    (hab : j.time < i.time) (hu : i.time/j.time * j.weight ≤ i.weight)
    (hx : 0 ≤ x) (hxy : x < y) (k : Job) :
    factor p i j y * (j.weight * ((y+j.time)^p-(x+j.time)^p) -
      k.weight * delta p y j.time) ≤
    i.weight * ((y+i.time)^p-(x+i.time)^p) - k.weight * delta p y i.time := by
  have hpos := zero_lt_one.trans_le hp
  have he := transfer_convex hp j.pos hab hx hxy.le
  have hd := sub_nonneg.mpr (Real.rpow_le_rpow (add_nonneg hx i.pos.le)
    (add_le_add_left hxy.le i.time) hpos.le)
  have hdel := delta_pos hpos (hx.trans hxy.le) j.pos
  have hm : factor p i j y * delta p y j.time = delta p y i.time :=
    div_mul_cancel₀ _ hdel.ne'
  rw [mul_sub, mul_left_comm (factor p i j y) k.weight, hm]
  unfold factor
  linarith only [mul_le_mul_of_nonneg_left he j.nonneg, mul_le_mul_of_nonneg_right hu hd]

private lemma compare_prefix {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) (i j : Job)
    (hab : j.time < i.time) (hu : i.time/j.time * j.weight ≤ i.weight)
    (B : List Job) (h : ∀ X Y, B = X ++ Y → 0 ≤ gain p t j X) :
    factor p i j (t+span B) * gain p t j B ≤ gain p t i B := by
  induction B using List.reverseRecOn with
  | nil => simp [gain, cost]
  | append_singleton B k ih =>
    have hb : ∀ X Y, B = X ++ Y → 0 ≤ gain p t j X := by
      intro X Y he
      exact h X (Y ++ [k]) (by rw [he, List.append_assoc])
    have hx := add_nonneg ht (span_nonneg B)
    have hxy := lt_add_of_pos_right (t + span B) k.pos
    have prev : factor p i j (t+span B + k.time) * gain p t j B ≤ gain p t i B := by
      rcases hx.eq_or_lt with hz | hz
      · cases B with
        | nil => simp [gain, cost]
        | cons l L => rw [span_cons] at hz; linarith only [hz, ht, l.pos, span_nonneg L]
      exact (mul_le_mul_of_nonneg_right (ratio_mono_convex hp j.pos hab hz hxy.le)
        (hb B [] (List.append_nil _).symm)).trans (ih hb)
    rw [gain_snoc, gain_snoc, span_append, span_cons, span_nil, add_zero,
      ← add_assoc t (span B) k.time]
    linarith only [prev, step hp i j hab hu hx hxy k]

theorem convex_long {p : ℝ} (hp : 1 ≤ p) (i j : Job) (hl : Local p i j)
    (hab : j.time < i.time) (t : ℝ) (ht : 0 ≤ t) (B : List Job) :
    Improve p t i j B := by
  by_contra hn
  have hh := prefix_nonneg p t i j B hn
  have hu := ratio_limit hp j.pos hab (adjacent p i j hl)
  have hy := add_nonneg ht (span_nonneg B)
  have hp' := zero_lt_one.trans_le hp
  have hr : 1 ≤ factor p i j (t+span B) := by
    apply (one_le_div (delta_pos hp' hy j.pos)).mpr
    unfold delta
    exact sub_le_sub (Real.rpow_le_rpow (add_nonneg hy j.pos.le)
      (add_le_add_right hab.le _) hp'.le) le_rfl
  have hg := (le_mul_of_one_le_left (hh B [] (List.append_nil _).symm) hr).trans
    (compare_prefix hp ht i j hab hu B hh)
  unfold gain at hg
  apply hn
  refine ⟨_, perm_swap i j B, ?_⟩
  rw [swap_cost, old_cost]
  linarith only [hg, adjacent p i j hl _ hy]

end PowerOrder
