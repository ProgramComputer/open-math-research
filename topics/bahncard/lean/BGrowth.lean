import BFreeze

/-! The right rate of a fixed choice and detection of the first stop. -/
noncomputable section
namespace Card
variable {m : Market} {f : Fn} {h l a b s t r x y : ℝ}

def slope (m : Market) (l s : ℝ) := if s < 1 then m.p*l else -drift m l
def speed (m : Market) (l : ℝ) (f : Fn) (s a : ℝ) :=
  slope m l s + f s + tail m f (s-1) - f (s-a)
def reachTime (s : ℝ) := if s < 1 then 1 else s+1

lemma reach_lt (s : ℝ) : s < reachTime s := by
  unfold reachTime
  split <;> linarith

lemma budget_rate (m : Market) (l : ℝ) (st : s ≤ t) (tr : t ≤ reachTime s) :
    budget m l t - budget m l s = (t-s)*slope m l s := by
  unfold slope
  split
  · rename_i h
    rw [reachTime,ite_eq_left h] at tr
    rw [budget_left _ _ h.le,budget_left _ _ tr]
    ring
  · rename_i h
    rw [budget_right _ _ (not_lt.mp h),budget_right _ _ ((not_lt.mp h).trans st)]
    ring

lemma gain_lower (hf : Law f) (st : s ≤ t) (tr : t ≤ reachTime s) :
    (t-s)*(slope m l s + f s + tail m f (s-1) - f (t-a)) ≤
      gain m l f t a - gain m l f s a := by
  unfold gain
  linarith [budget_rate m l st tr,hf.cum.lower st,hf.cum.upper (sub_le_sub_right st a),
    (cum_tail m hf.cum).lower (sub_le_sub_right st 1)]

lemma gain_upper (hf : Law f) (st : s ≤ t) (tr : t ≤ reachTime s) :
    gain m l f t a - gain m l f s a ≤
      (t-s)*(slope m l s + f t + tail m f (t-1) - f (s-a)) := by
  unfold gain
  linarith [budget_rate m l st tr,hf.cum.upper st,hf.cum.lower (sub_le_sub_right st a),
    (cum_tail m hf.cum).upper (sub_le_sub_right st 1)]

lemma speed_positive (hf : Law f) (hl : 0 < l)
    (live : ¬ Quiet m l f s) (ha : Cut m f s a) : 0 < speed m l f s a := by
  unfold speed slope
  have ht := le_max_left 0 (f (s-1)-(1-m.p))
  unfold tail
  split
  · linarith [mul_pos m.pp hl,hf.mono (show s-a ≤ s by linarith [ha.nn])]
  rename_i h
  rcases ha.le.eq_or_lt with e|e
  · rw [e]
    have gt := lt_of_not_ge fun le => live ⟨not_lt.mp h,le⟩
    rcases le_total (f (s-1)) (1-m.p) with h1|h1
    · rw [min_eq_left h1] at gt
      linarith
    · rw [min_eq_right h1] at gt
      linarith [le_max_right 0 (f (s-1)-(1-m.p))]
  · unfold drift
    linarith [ha.left e,mul_pos (mul_pos m.pp m.bp) hl]

lemma Touch.grow (H : Touch m h l f s a) (hf : Path m h l f)
    (hh : Safe m h) (hl : UnitSeg l) (hp : 0 < l) (live : ¬ Quiet m l f s)
    (below : f s < 1) (st : s < t) : f s < f t := by
  have law := hf.law hh.1 hl
  have pos := speed_positive law hp live (H.exact hf hl hh).1
  obtain ⟨d,hd,cont⟩ := law.cont (s-a) (speed m l f s a/2) (by linarith)
  let u := min t (min (s+d) (reachTime s))
  have su : s < u := lt_min st (lt_min (by linarith) (reach_lt _))
  have ut : u ≤ t := min_le_left _ _
  have ub : u ≤ min (s+d) (reachTime s) := min_le_right _ _
  have c := (cont (u-a) (by linarith) (by linarith [ub.trans (min_le_left _ _)])).2
  unfold speed at c pos
  have po : 0 < slope m l s + f s + tail m f (s-1) - f (u-a) := by linarith
  by_contra! bad
  have low := (hf.mono ut).trans bad
  have high := hf.cap u (H.time.trans su.le) (low.trans_lt below) a H.lo H.hi
  linarith [H.eq, mul_pos (sub_pos.mpr su) po,
    gain_lower (m := m) (l := l) (a := a) law su.le (ub.trans (min_le_right _ _)),
    mul_le_mul_of_nonneg_left low (hh.1.1.le.trans H.lo)]

structure Rising (m : Market) (l : ℝ) (f : Fn) (r : ℝ) : Prop where
  strict : ∀ x y, 0 ≤ x → x < y → y ≤ r → f x < f y
  live : ∀ x, 0 ≤ x → x < r → ¬Quiet m l f x
  eq : ∀ x, 0 ≤ x → x ≤ r → EqualAt m l f x

lemma Path.rise (hf : Path m h l f) (hh : Safe m h) (hl : UnitSeg l)
    (hp : 0 < l) (_hr : 0 ≤ r) (earlier : ∀ z, 0 ≤ z → z < r → f z < f r) :
    Rising m l f r := by
  have live : ∀ x, 0 ≤ x → x < r → ¬Quiet m l f x :=
    fun x hx xr q => (earlier x hx xr).ne (hf.freeze hl hh.1 q xr.le).symm
  have hit : ∀ x, 0 ≤ x → x ≤ r → ∃ a, Touch m h l f x a := by
    intro x hx xr
    obtain ⟨s,a,sx,eq,_,H⟩ := hf.first hh.1 hl hx
    rcases sx.eq_or_lt with e|e
    · exact ⟨a,e ▸ H⟩
    have sr := e.trans_le xr
    have bd := (earlier s H.time sr).trans_le (hf.top _)
    exact ((H.grow hf hh hl hp (live s H.time sr) bd e).ne eq).elim
  refine ⟨?_,live,?_⟩
  · intro x y hx xy yr
    have xr := xy.trans_le yr
    obtain ⟨a,H⟩ := hit x hx xr.le
    exact H.grow hf hh hl hp (live x hx xr) ((earlier x hx xr).trans_le (hf.top r)) xy
  · intro x hx xr
    obtain ⟨a,H⟩ := hit x hx xr
    exact (H.exact hf hl hh).2

end Card
