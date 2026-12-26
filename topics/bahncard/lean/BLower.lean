import BCut

/-! The first small positive level of an arbitrary rival's advantage.
No smoothness or one-sided ordering near the origin is assumed. -/
noncomputable section
namespace Card
variable {m : Market} {a t u v e C : ℝ} {f g : Fn}

lemma drift_pos (m : Market) (h : v ≤ 1) : 0 < drift m v :=
  mul_pos m.pp (sub_pos.mpr ((mul_le_of_le_one_right m.bn h).trans_lt m.bl))

lemma limit_eq (m : Market) (u : ℝ) : limit m u = drift m u + (1-m.p) := by
  unfold limit drift
  ring

lemma budget_left (m : Market) (u : ℝ) (h : t ≤ 1) :
    budget m u t = m.p*u*t := by
  rw [budget,min_eq_left h,max_eq_left (sub_nonpos.mpr h)]
  ring

lemma budget_right (m : Market) (u : ℝ) (h : 1 ≤ t) :
    budget m u t = m.p*u - drift m u*(t-1) := by
  rw [budget,min_eq_right h,max_eq_right (sub_nonneg.mpr h),mul_one]

lemma tail_step (hf : Law f) (hg : Law g) (he : 0 ≤ e)
    (d : ∀ s, s ≤ t-1 → g s ≤ f s + e) :
    area (tail m g) (t-1) ≤ area (tail m f) (t-1) + max 0 (t-1)*e := by
  have cf := cum_tail m hf.cum
  have cg := cum_tail m hg.cum
  rcases le_total (t-1) 0 with ht|ht
  · simp [cg.area_zero _ ht,cf.area_zero _ ht,max_eq_left ht]
  rw [max_eq_right ht]
  have h := inc_le cg cf ht e (by
    intro s _ hs
    unfold tail
    apply max_le
    · exact add_nonneg (le_max_left _ _) he
    · linarith [le_max_right 0 (f s - (1-m.p)), d s (by linarith)])
  rw [cg.area_zero _ le_rfl,cf.area_zero _ le_rfl] at h
  linarith

lemma compare_first (hf : Law f) (hg : Law g) (he : 0 ≤ e)
    (d : ∀ s, s ≤ t → g s ≤ f s + e) (eq : g t = f t + e) (ha : 0 ≤ a) :
    cost m f t a ≤ cost m g t a + max 0 (t-1)*e := by
  have h := inc_le hg.cum hf.cum (show t-a ≤ t by linarith) e (fun s _ => d s)
  unfold cost
  rw [eq]
  linarith [tail_step (m := m) (t := t) hf hg he (fun x hx => d x (by linarith))]

lemma below_all (hc : 0 < C) (hf : Law f) (hg : Law g)
    (sol : ∀ s, 0 < s → EqualAt m v f s)
    (ok : Meets m C g (ratio m u)) (uv : u < v) (t : ℝ) : g t ≤ f t := by
  by_contra! gt
  have ht : 0 < t := lt_of_not_ge fun nt =>
    gt.ne (by rw [hf.zero _ nt,hg.zero _ nt])
  have hp := mul_pos (mul_pos m.pp m.bp) (sub_pos.mpr uv)
  let e := min (g t-f t) (m.p*m.b*(v-u))
  have he : 0 < e := lt_min (sub_pos.mpr gt) hp
  have hd : e ≤ m.p*m.b*(v-u) := min_le_right _ _
  have hc' : NearOn (fun s => g s - f s) 0 t := by
    intro x _ _ ε ep
    obtain ⟨d,dp,lo⟩ := hf.cont x (ε/2) (by linarith)
    obtain ⟨r,rp,hi⟩ := hg.cont x (ε/2) (by linarith)
    refine ⟨min d r,lt_min dp rp,?_⟩
    intro y _ _ l h
    have hl := min_le_left d r
    have hr := min_le_right d r
    have := lo y (by linarith) (by linarith)
    have := hi y (by linarith) (by linarith)
    constructor <;> linarith
  obtain ⟨s,hs,_,eq,prev⟩ := first_level (z := e) ht.le hc'
    (by rw [hf.at0,hg.at0]; linarith) (min_le_left _ _)
  have sp : 0 < s := by
    rcases hs.eq_or_lt with rfl|lt
    · rw [hf.at0,hg.at0] at eq
      linarith
    exact lt
  have cmp : ∀ x, x ≤ s → g x ≤ f x + e := by
    intro x hx
    rcases hx.eq_or_lt with rfl|lt
    · linarith
    rcases le_total x 0 with nx|nx
    · rw [hg.zero _ nx,hf.zero _ nx]
      linarith
    linarith [prev x nx lt]

  obtain ⟨a,ha⟩ := cut_exists m hg s
  obtain ⟨b,hb⟩ := cut_exists m hf s
  have h1 := hb.minimal hf ha.le
  have h2 := sol _ sp _ hb
  have h3 := compare_first (m := m) hf hg he.le cmp (by linarith) ha.nn
  have h4 := meets_cost hc hg ok sp ha
  have h5 := mul_lt_mul_of_pos_left uv m.pp
  rcases le_total s 1 with h|h
  · rw [budget_left _ _ h] at h2 h4
    rw [max_eq_left (sub_nonpos.mpr h)] at h3
    linarith [mul_lt_mul_of_pos_right h5 sp]
  · rw [budget_right _ _ h] at h2 h4
    rw [max_eq_right (sub_nonneg.mpr h)] at h3
    unfold drift at h2 h4
    linarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr h)]

lemma optimal (hc : 0 < C) (hf : Law f) (hv : Interior v)
    (sol : ∀ t, 0 < t → EqualAt m v f t) (top : ∀ t, f t ≤ limit m v) :
    Best m C (ratio m v) := by
  refine ⟨⟨f,hf,fun T ht => (EqualAt.bill hf sol hc ht).le⟩,?_⟩
  intro g hg α hα
  let u := (α-1)/(1-m.b)
  have hd := sub_pos.mpr m.bl
  have hu : ratio m u = α := by rw [ratio,mul_div_cancel₀ _ hd.ne']; ring
  by_contra! lt
  rw [← hu] at lt hα
  have uv : u < v := (mul_lt_mul_iff_right₀ hd).mp (lt_of_add_lt_add_left lt)
  have comp := below_all hc hf hg sol hα uv
  have diff : 0 < drift m u - drift m v := by
    unfold drift
    linarith [mul_pos (mul_pos m.pp m.bp) (sub_pos.mpr uv)]
  obtain ⟨n,hn⟩ := exists_nat_gt (m.p*u/(drift m u - drift m v))
  have key := (div_lt_iff₀ diff).mp hn
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨a,ha⟩ := cut_exists m hg (n+1)
  have h1 := meets_cost hc hg hα (by linarith) ha
  rw [budget_right _ _ (by linarith)] at h1
  have cg := cum_tail m hg.cum
  have h2 := cg.upper (show (0:ℝ) ≤ (n:ℝ)+1-1 by linarith)
  rw [cg.area_zero _ le_rfl] at h2
  have bd : tail m g (n+1-1) ≤ drift m v := by
    apply max_le (drift_pos m hv.2.le).le
    have hh := (comp (n+1-1)).trans (top _)
    rw [limit_eq] at hh
    linarith
  linarith [mul_le_mul_of_nonneg_left bd hn0,cost_nonneg hg ha]

end Card
