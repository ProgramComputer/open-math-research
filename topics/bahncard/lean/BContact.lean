import BRecord

/-! The record at each height and its time regularity. -/
noncomputable section
namespace Card
variable {m : Market} {f : Fn} {h l a b s t x y u v : ℝ}

structure Touch (m : Market) (h l : ℝ) (f : Fn) (s a : ℝ) : Prop where
  time : 0 ≤ s
  lo : h ≤ a
  hi : a ≤ 1
  eq : gain m l f s a = a*f s
  opt : ∀ b, h ≤ b → b ≤ 1 → gain m l f s b ≤ b*f s

lemma Path.lip (hh : lengths h) (hl : UnitSeg l) (hf : Path m h l f)
    (st : s ≤ t) : h*(f t-f s) ≤ 3*(t-s) := by
  rcases le_total t 0 with nt|ht
  · rw [hf.zero t nt,hf.zero s (st.trans nt)]
    linarith
  rcases (hf.top s).eq_or_lt with e|e
  · linarith [mul_nonpos_of_nonneg_of_nonpos hh.1.le
      (show f t-f s ≤ 0 by linarith [hf.top t])]
  obtain ⟨r,a,hr,rt,ha,a1,reach⟩ := hf.reach t ht
  have ap := hh.1.trans_le ha
  have mul := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (hf.mono st))
  rcases le_total r s with rs|rs
  · have h1 := hf.cap _ hr ((hf.mono rs).trans_lt e) _ ha a1
    linarith [mul_le_mul_of_nonneg_left (hf.mono rs) ap.le]
  rcases le_total s 0 with ns|hs
  · have h1 := gain_step m hf.toWeak hl ap.le hr
    rw [gain_zero m hf.toWeak l ap.le] at h1
    linarith [mul_nonpos_of_nonneg_of_nonpos m.pn (sub_nonpos.mpr a1),
      mul_nonneg ap.le (hf.nn s)]
  · linarith [hf.cap _ hs e _ ha a1,gain_step m hf.toWeak hl ap.le rs]

lemma Path.law (hh : lengths h) (hl : UnitSeg l) (hf : Path m h l f) : Law f := by
  refine ⟨hf.mono,hf.zero,hf.top,?_⟩
  intro x ε he
  have hp := hh.1
  refine ⟨h*ε/3,by positivity,?_⟩
  intro y lo hi
  rcases le_total x y with e|e
  · have b := hf.lip hh hl e
    exact ⟨by linarith [hf.mono e], (mul_le_mul_iff_right₀ hp).mp (by linarith)⟩
  · have b := hf.lip hh hl e
    exact ⟨(mul_le_mul_iff_right₀ hp).mp (by linarith),by linarith [hf.mono e]⟩

lemma Path.first (hh : lengths h) (hl : UnitSeg l) (hf : Path m h l f)
    (ht : 0 ≤ t) : ∃ s a, s ≤ t ∧ f s = f t ∧
      (∀ x, 0 ≤ x → x < s → f x < f s) ∧ Touch m h l f s a := by
  have law := hf.law hh hl
  obtain ⟨s,hs,st,eq,early⟩ := first_level ht (near_all law.cont)
    (hf.mono ht) (le_refl (f t))
  obtain ⟨r,a,hr,rs,ha,a1,reach⟩ := hf.reach s hs
  have ap := hh.1.trans_le ha
  have es : r = s := by
    rcases rs.eq_or_lt with e|e
    · exact e
    have lt := early r hr e
    have h1 := hf.cap r hr (lt.trans_le (hf.top t)) a ha a1
    rw [eq] at reach
    linarith [mul_lt_mul_of_pos_left lt ap]
  subst r
  have upper : ∀ b, h ≤ b → b ≤ 1 → gain m l f s b ≤ b*f s := by
    intro b hb b1
    rcases hs.eq_or_lt with e|e
    · subst s
      rw [gain_zero m hf.toWeak l (hh.1.le.trans hb),law.at0,mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos m.pn (sub_nonpos.mpr b1)
    apply le_of_forall_pos_le_add
    intro ε he
    let x := max 0 (s-ε/3)
    have hx : 0 ≤ x := le_max_left _ _
    have xs : x < s := max_lt e (by linarith)
    have h1 := hf.cap x hx ((early x hx xs).trans_le (hf.top t)) b hb b1
    have h2 := gain_step m hf.toWeak hl (hh.1.le.trans hb) xs.le
    have h3 : s-ε/3 ≤ x := le_max_right _ _
    linarith [mul_le_mul_of_nonneg_left (hf.mono xs.le) (hh.1.le.trans hb)]
  exact ⟨s,a,st,eq,by rw [eq];exact early,hs,ha,a1,le_antisymm (upper a ha a1) reach,upper⟩

end Card
