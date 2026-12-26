import BError

/-! Both directions of the exact integration step. -/
noncomputable section
namespace Card
variable {m : Market} {f : Fn} {h l a b s t r x y : ℝ}

lemma allowance {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (w : ℝ) :
    ∃ e : ℝ, 0 < e ∧ e < u ∧ e ≤ v ∧ e*w ≤ v := by
  have k : 0 < max 1 w := lt_max_of_lt_left zero_lt_one
  let e := min (u/2) (v / max 1 w)
  have p : 0 < e := lt_min (by linarith) (div_pos hv k)
  have hh : e * max 1 w ≤ v := (le_div_iff₀ k).mp (min_le_right _ _)
  refine ⟨e,p,?_,?_,(mul_le_mul_of_nonneg_left (le_max_right _ _) p.le).trans hh⟩
  · have he : e ≤ u/2 := min_le_left _ _
    linarith
  · linarith [mul_le_mul_of_nonneg_left (le_max_left 1 w) p.le]

lemma Rising.system (H : Rising m l f r) (hf : Law f)
    (hs : 0 ≤ s) (sr : s < r) : SystemAt m l f s := by
  obtain ⟨a,P⟩ := pivot_exists m hf hs
  rw [P.system hf H.strict sr.le]
  let v := speed m l f s a / a
  have hp := P.pos
  have av : a*v = speed m l f s a := mul_div_cancel₀ _ hp.ne'
  intro ε he
  obtain ⟨e,ep,ea,le,le'⟩ := allowance hp (mul_pos hp he) (v+ε+1)
  obtain ⟨d,hd,c⟩ := err_squeeze P hf H.strict hs sr l e ep
  refine ⟨min d (r-s),lt_min hd (sub_pos.mpr sr),?_⟩
  intro t st ht
  have h1 := c t st (by linarith [min_le_left d (r-s)])
  have tr : t ≤ r := by linarith [min_le_right d (r-s)]
  rw [(err_iff hf).mpr (H.eq t (hs.trans st.le) tr),
    (err_iff hf).mpr (H.eq s hs sr.le)] at h1
  change (v-ε)*(t-s) ≤ f t-f s ∧ f t-f s ≤ (v+ε)*(t-s)
  have u1 : a*(v-ε) ≤ speed m l f s a - e := by linarith
  have u2 : speed m l f s a + e ≤ (a-e)*(v+ε) := by linarith
  constructor
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [h1.2,mul_le_mul_of_nonneg_right u1 (sub_nonneg.mpr st.le)]
  · apply (mul_le_mul_iff_right₀ (sub_pos.mpr ea)).mp
    linarith only [h1.1,mul_le_mul_of_nonneg_right u2 (sub_nonneg.mpr st.le)]

lemma Shot.error_rate (H : Shot m l f r) (hs : 0 ≤ s) (sr : s < r) :
    Rate (err m l f) s 0 := by
  obtain ⟨a,P⟩ := pivot_exists m H.law hs
  have rate := (P.system H.law H.strict sr.le l).mp (H.ode s hs sr)
  let v := speed m l f s a / a
  have hp := P.pos
  have av : a*v = speed m l f s a := mul_div_cancel₀ _ hp.ne'
  intro ε he
  obtain ⟨e,ep,ea,_,le⟩ := allowance hp he (a+1+max 0 v)
  obtain ⟨d,hd,c⟩ := err_squeeze P H.law H.strict hs sr l e ep
  obtain ⟨u,hu,k⟩ := rate e ep
  refine ⟨min d u,lt_min hd hu,?_⟩
  intro t st ht
  have h1 := c t st (by linarith [min_le_left d u])
  have h2 := k t st (by linarith [min_le_right d u])
  change (v-e)*(t-s) ≤ f t-f s ∧ f t-f s ≤ (v+e)*(t-s) at h2
  have u1 : (0:ℝ)-ε ≤ (a-e)*(v-e) - (speed m l f s a+e) := by
    linarith [mul_le_mul_of_nonneg_left (le_max_right 0 v) ep.le,sq_nonneg e]
  have u2 : a*(v+e)-(speed m l f s a-e) ≤ 0+ε := by
    linarith [mul_nonneg ep.le (le_max_left 0 v)]
  constructor
  · linarith only [h1.1,mul_le_mul_of_nonneg_left h2.1 (sub_nonneg.mpr ea.le),
      mul_le_mul_of_nonneg_right u1 (sub_nonneg.mpr st.le)]
  · linarith only [h1.2,mul_le_mul_of_nonneg_left h2.2 hp.le,
      mul_le_mul_of_nonneg_right u2 (sub_nonneg.mpr st.le)]

/-- A continuous function with zero right rate is constant, by a tilted
maximum. No derivative at the right endpoint is needed. -/
lemma flat_aux (hf : ∀ z, ContinuousAtR f z)
    (hz : ∀ s, 0 ≤ s → s < t → Rate f s 0) (ht : 0 ≤ t)
    (w : ℝ) (hw : w = 1 ∨ w = -1) : w*f 0 ≤ w*f t := by
  by_contra! neg
  have tp : 0 < t := ht.lt_of_ne (by intro e; rw [e] at neg; exact lt_irrefl _ neg)
  let e := (w*f 0-w*f t)/t
  have ep : 0 < e := div_pos (sub_pos.mpr neg) tp
  have et : e*t = w*f 0-w*f t := div_mul_cancel₀ _ tp.ne'
  let g := fun x => w*f x+e/2*x
  have c : NearOn g 0 t := by
    intro x _ _ ε he
    obtain ⟨d,hd,k⟩ := hf x (ε/2) (by linarith)
    refine ⟨min d (ε/e),lt_min hd (div_pos he ep),?_⟩
    intro y _ _ l h
    have := min_le_left d (ε/e)
    have := min_le_right d (ε/e)
    have b := k y (by linarith) (by linarith)
    have := (le_div_iff₀ ep).mp (show x-y ≤ ε/e by linarith)
    have := (le_div_iff₀ ep).mp (show y-x ≤ ε/e by linarith)
    unfold g
    rcases hw with rfl|rfl <;> constructor <;> linarith
  obtain ⟨s,hs,st,peak⟩ := peak_on ht c
  have h1 := peak 0 le_rfl ht
  have sl : s < t := by
    rcases st.eq_or_lt with eq|lt
    · rw [eq] at h1
      unfold g at h1
      linarith
    exact lt
  obtain ⟨d,hd,k⟩ := hz s hs sl (e/4) (by linarith)
  let y := min (s+d) t
  have sy : s < y := lt_min (by linarith) sl
  have b := k y sy (min_le_left _ _)
  have u := peak y (hs.trans sy.le) (min_le_right _ _)
  unfold g at u
  have v := mul_pos ep (sub_pos.mpr sy)
  rcases hw with rfl|rfl <;> linarith

lemma Shot.eq (H : Shot m l f r) (hl : UnitSeg l) (ht : 0 ≤ t) (tr : t ≤ r) :
    EqualAt m l f t := by
  apply (err_iff H.law).mp
  have d := flat_aux (err_cont m H.law hl)
    (fun s hs st => H.error_rate hs (st.trans_le tr)) ht
  linarith [d 1 (.inl rfl), d (-1) (.inr rfl),err_zero m H.law l]

lemma Landed.shot (H : Landed m l f r) : Shot m l f r :=
  ⟨H.law,H.pos,H.pre.strict,fun _ ht tr => H.pre.system H.law ht tr,
    fun t ht tr => lt_of_not_ge fun h =>
      H.pre.live t (zero_le_one.trans ht) tr ⟨ht,h⟩,H.stop⟩

end Card
