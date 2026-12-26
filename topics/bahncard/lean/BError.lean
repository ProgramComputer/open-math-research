import BPivot

/-! The residual of the integrated equation. Its right derivative
vanishes exactly when the threshold curve has the specified rate. -/
noncomputable section
namespace Card
variable {m : Market} {f : Fn} {h l a b s t r x y : ℝ}

def err (m : Market) (l : ℝ) (f : Fn) (t : ℝ) :=
  sInf {z | ∃ a, Cut m f t a ∧ z = cost m f t a - budget m l t}

lemma err_eq (hf : Law f) (ha : Cut m f t a) (l : ℝ) :
    err m l f t = cost m f t a - budget m l t := by
  unfold err
  have e : {z | ∃ b, Cut m f t b ∧ z = cost m f t b - budget m l t} =
      {cost m f t a - budget m l t} := by
    ext z
    constructor
    · rintro ⟨b,hb,rfl⟩
      rw [hb.same hf ha]
      exact rfl
    · rintro (rfl : z = _)
      exact ⟨a,ha,rfl⟩
  rw [e,csInf_singleton]

lemma err_iff (hf : Law f) : err m l f t = 0 ↔ EqualAt m l f t := by
  constructor
  · intro e a ha
    rw [err_eq hf ha] at e
    exact sub_eq_zero.mp e
  intro sol
  obtain ⟨a,ha⟩ := cut_exists m hf t
  rw [err_eq hf ha,sol a ha,sub_self]

lemma err_diff (hf : Law f) (ha : Cut m f s a) (t l : ℝ) :
    err m l f t - err m l f s ≤ a*(f t-f s) - (gain m l f t a-gain m l f s a) := by
  obtain ⟨b,hb⟩ := cut_exists m hf t
  rw [err_eq hf ha,err_eq hf hb,gain_cost,gain_cost]
  linarith [hb.minimal hf ha.le]

lemma err_bd (m : Market) (hf : Law f) (hl : UnitSeg l) (st : s ≤ t) :
    -(3*(t-s)) ≤ err m l f t - err m l f s ∧
      err m l f t - err m l f s ≤ f t - f s + (t-s) := by
  obtain ⟨a,ha⟩ := cut_exists m hf s
  obtain ⟨b,hb⟩ := cut_exists m hf t
  constructor
  · linarith [err_diff hf hb s l,gain_step m hf.weak hl hb.nn st,
      mul_nonneg hb.nn (sub_nonneg.mpr (hf.mono st))]
  · linarith [err_diff hf ha t l,gain_step m hf.weak hl ha.nn st,
      mul_le_mul_of_nonneg_right ha.le (sub_nonneg.mpr (hf.mono st))]

lemma err_cont (m : Market) (hf : Law f) (hl : UnitSeg l) (s : ℝ) :
    ContinuousAtR (err m l f) s := by
  intro ε he
  obtain ⟨d,hd,hh⟩ := hf.cont s (ε/2) (by linarith)
  refine ⟨min d (ε/4),lt_min hd (by linarith),?_⟩
  intro t ht tt
  have l1 := min_le_left d (ε/4)
  have l2 := min_le_right d (ε/4)
  have := hh t (by linarith) (by linarith)
  rcases le_total t s with st|st
  · constructor <;> linarith [err_bd m hf hl st]
  · constructor <;> linarith [err_bd m hf hl st]

lemma err_zero (m : Market) (hf : Law f) (l : ℝ) : err m l f 0 = 0 := by
  have c : Cut m f 0 1 := cut_one (by linarith [hf.at0,hf.nn (0-1),m.pp])
  rw [err_eq hf c,gain_zero_aux]
  where
    gain_zero_aux : cost m f 0 1 - budget m l 0 = 0 := by
      have e := gain_zero m hf.weak l zero_le_one
      rw [gain_cost] at e
      linarith [hf.at0]

/-- Compare the minimum at its two optimizing lengths. -/
lemma err_squeeze (P : Pivot m f s a) (hf : Law f) (inc : Increasing f r)
    (hs : 0 ≤ s) (sr : s < r) (l : ℝ) (e : ℝ) (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ t, s < t → t ≤ s+d →
      (a-e)*(f t-f s) - (speed m l f s a+e)*(t-s) ≤ err m l f t - err m l f s ∧
      err m l f t - err m l f s ≤ a*(f t-f s) - (speed m l f s a-e)*(t-s) := by
  obtain ⟨u,hu,cf⟩ := hf.cont s (e/3) (by linarith)
  obtain ⟨v,hv,cp⟩ := hf.cont (s-a) (e/3) (by linarith)
  obtain ⟨w,hw,cg⟩ := hf.cont (s-1) (e/3) (by linarith)
  obtain ⟨z,hz,cb⟩ := P.close hf inc hs sr (min e v) (lt_min he hv)
  refine ⟨min (min u v) (min w (min z (reachTime s-s))),
    lt_min (lt_min hu hv) (lt_min hw (lt_min hz (sub_pos.mpr (reach_lt _)))),?_⟩
  intro t st td
  rw [← sub_le_iff_le_add'] at td
  rcases le_min_iff.mp td with ⟨d1,d2⟩
  obtain ⟨l1,l2⟩ := le_min_iff.mp d1
  obtain ⟨l3,h4⟩ := le_min_iff.mp d2
  obtain ⟨l4,l5⟩ := le_min_iff.mp h4
  have tr : t ≤ reachTime s := by linarith
  have b1 := (cf t (by linarith) (by linarith)).2
  have b2 := (cp (t-a) (by linarith) (by linarith)).2
  have b3 := (cg (t-1) (by linarith) (by linarith)).2
  constructor
  · obtain ⟨b,Q⟩ := cut_exists m hf t
    have cc := cb t st (by linarith) b Q
    have ba : a-e ≤ b := by linarith [min_le_left e v]
    have b4 : f (s-a) - e/3 ≤ f (s-b) := by
      rcases le_total b a with le|le
      · linarith [hf.mono (show s-a ≤ s-b by linarith)]
      · exact (cp _ (by linarith [min_le_right e v]) (by linarith)).1
    have htail : tail m f (t-1) ≤ tail m f (s-1) + e/3 := by
      unfold tail
      apply max_le
      · linarith [le_max_left 0 (f (s-1)-(1-m.p))]
      · linarith [le_max_right 0 (f (s-1)-(1-m.p))]
    have hspeed : slope m l s + f t + tail m f (t-1) - f (s-b) ≤ speed m l f s a+e := by
      unfold speed
      linarith
    linarith only [err_diff hf Q s l,gain_upper (m := m) (a := b) (l := l) hf st.le tr,
      mul_le_mul_of_nonneg_left hspeed (sub_nonneg.mpr st.le),
      mul_le_mul_of_nonneg_right ba (sub_nonneg.mpr (hf.mono st.le))]
  · have hspeed : speed m l f s a-e ≤ slope m l s + f s + tail m f (s-1) - f (t-a) := by
      unfold speed
      linarith
    linarith only [err_diff hf P.toCut t l,gain_lower (m := m) (a := a) (l := l) hf st.le tr,
      mul_le_mul_of_nonneg_left hspeed (sub_nonneg.mpr st.le)]

end Card
