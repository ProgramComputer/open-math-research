import BContact

/-! Uniform removal of the artificial lower bound on length. -/
noncomputable section
namespace Card
variable {m : Market} {f : Fn} {h l a b s t x y u v : ℝ}

lemma Touch.cost_le (H : Touch m h l f t a) (hb : h ≤ b) (b1 : b ≤ 1) :
    cost m f t a ≤ cost m f t b := by
  have eq := H.eq
  have le := H.opt b hb b1
  rw [gain_cost] at eq le
  linarith

lemma Touch.large (H : Touch m h l f t a) (hf : Law f) (a1 : a < 1) :
    m.p ≤ f t - f (t-a) := by
  by_contra! neg
  obtain ⟨d,hd,he⟩ := hf.cont (t-a) ((m.p-(f t-f (t-a)))/2) (by linarith)
  let b := min 1 (a+d)
  have ab : a < b := lt_min a1 (by linarith)
  have bd : b ≤ a+d := min_le_right _ _
  have lb := he (t-b) (by linarith) (by linarith)
  have lt : f t-f (t-b) < m.p := by linarith
  have ub := H.cost_le (H.lo.trans ab.le) (min_le_left _ _)
  unfold cost at ub
  linarith [hf.cum.lower (show t-b ≤ t-a by linarith),
    mul_lt_mul_of_pos_left lt (sub_pos.mpr ab)]

lemma Touch.cut (H : Touch m h l f t a) (hf : Law f) (hh : lengths h) (ha : h < a) :
    Cut m f t a := by
  refine ⟨(hh.1.trans ha).le,H.hi,H.large hf,?_⟩
  by_contra! neg
  obtain ⟨d,hd,he⟩ := hf.cont (t-a) ((f t-f (t-a)-m.p)/2) (by linarith)
  let b := max h (a-d)
  have ba : b < a := max_lt ha (by linarith)
  have bd : a-d ≤ b := le_max_right _ _
  have lb := he (t-b) (by linarith) (by linarith)
  have lt : m.p < f t-f (t-b) := by linarith
  have ub := H.cost_le (le_max_left _ _) (ba.le.trans H.hi)
  unfold cost at ub
  linarith [hf.cum.upper (show t-a ≤ t-b by linarith),
    mul_lt_mul_of_pos_left lt (sub_pos.mpr ba)]

lemma Touch.earlier (H : Touch m h l f t a) (hf : Path m h l f) (hl : UnitSeg l)
    (hh : lengths h) (hxy : x ≤ t) : a*(f t-f x) ≤ 3*(t-x) := by
  have ap := hh.1.trans_le H.lo
  rcases (hf.top x).eq_or_lt with ex|ex
  · linarith [mul_nonpos_of_nonneg_of_nonpos ap.le
      (show f t-f x ≤ 0 by linarith [hf.top t])]
  rcases le_total x 0 with xn|xn
  · have d := gain_step m hf.toWeak hl ap.le H.time
    rw [gain_zero m hf.toWeak l ap.le] at d
    linarith [H.eq,mul_nonpos_of_nonneg_of_nonpos m.pn (sub_nonpos.mpr H.hi),
      mul_nonneg ap.le (hf.nn x)]
  linarith [H.eq,hf.cap x xn ex a H.lo H.hi,gain_step m hf.toWeak hl ap.le hxy]

def radius (m : Market) (j : ℕ) := (m.p/6)^j
lemma radius_pos (m : Market) (j : ℕ) : 0 < radius m j :=
  pow_pos (by linarith [m.pp]) _

lemma radius_le (m : Market) (j : ℕ) : radius m j ≤ 1 :=
  pow_le_one₀ (by linarith [m.pp]) (by linarith [m.pl])

lemma radius_bound (hf : Path m h l f) (hl : UnitSeg l) (hh : lengths h)
    (j : ℕ) (H : Touch m h l f t a) (ht : f t ≤ j*m.p/2) :
    radius m j ≤ a := by
  have law := hf.law hh hl
  induction j generalizing t a with
  | zero =>
    rcases H.hi.eq_or_lt with e|e
    · simp [radius,e]
    have h1 := H.large law e
    simp only [Nat.cast_zero,zero_mul,zero_div] at ht
    linarith [m.pp,law.nn (t-a)]
  | succ j ih =>
    rcases H.hi.eq_or_lt with e|e
    · exact e.symm ▸ radius_le m (j+1)
    have h1 := H.large law e
    obtain ⟨x,hx,xt,eq,_⟩ := first_level H.time (z := f t - m.p/2) (near_all law.cont)
      (by linarith [law.at0,law.nn (t-a),m.pp]) (by linarith [m.pp])
    obtain ⟨u,b,ux,eu,_,U⟩ := hf.first hh hl hx
    rw [Nat.cast_add_one] at ht
    have h2 := ih U (by linarith)
    have lt : t-a < u := lt_of_not_ge fun hu => by
      linarith [law.mono hu,m.pp]
    have h3 := U.earlier hf hl hh lt.le
    have bp := hh.1.trans_le U.lo
    rw [radius,pow_succ]
    change radius m j*(m.p/6) ≤ a
    linarith [mul_le_mul_of_nonneg_left (show m.p/2 ≤ f u-f (t-a) by linarith) bp.le,
      mul_le_mul_of_nonneg_right h2 m.pn]

def Safe (m : Market) (h : ℝ) : Prop :=
  lengths h ∧ ∃ j : ℕ, 1 ≤ j*m.p/2 ∧ h < radius m j

lemma safe_exists (m : Market) : ∃ h, Safe m h := by
  obtain ⟨j,hj⟩ := exists_nat_gt (2/m.p)
  have := radius_pos m j
  exact ⟨radius m j/2,⟨by linarith,by linarith [radius_le m j]⟩,j,
    by linarith [(div_lt_iff₀ m.pp).mp hj],by linarith⟩

lemma Touch.exact (H : Touch m h l f t a) (hf : Path m h l f) (hl : UnitSeg l)
    (hh : Safe m h) : Cut m f t a ∧ EqualAt m l f t := by
  obtain ⟨j,hj,small⟩ := hh.2
  have law := hf.law hh.1 hl
  have ha := H.cut law hh.1
    (small.trans_le (radius_bound hf hl hh.1 j H ((law.top t).trans hj)))
  refine ⟨ha,fun b hb => ?_⟩
  rw [hb.same law ha]
  have := H.eq
  rw [gain_cost] at this
  linarith

end Card
