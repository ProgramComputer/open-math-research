import BLower

/-! Bounds on the dependence of the integrated equation on time and length.
The running maximum uses distribution functions before continuity is known. -/
noncomputable section
namespace Card

variable {m : Market} {f g : Fn} {h l a b s t x y u v : ℝ}
structure Weak (f : Fn)  : Prop extends Cumulative f where
  top : ∀ x, f x ≤ 1

lemma Law.weak (hf : Law f) : Weak f := ⟨hf.cum,hf.top⟩

def UnitSeg (t : ℝ) := 0 ≤ t ∧ t ≤ 1

def gain (m : Market) (l : ℝ) (f : Fn) (t a : ℝ) :=
  budget m l t + m.p*(a-1) + (area f t - area f (t-a)) + area (tail m f) (t-1)

lemma gain_cost (m : Market) (l : ℝ) (f : Fn) (t a : ℝ) :
    gain m l f t a = a*f t + budget m l t - cost m f t a := by
  unfold gain cost
  ring

lemma weak_tail (m : Market) (hf : Weak f) : Weak (tail m f) :=
  ⟨cum_tail m hf.toCumulative, fun t => max_le zero_le_one (by linarith [m.pl,hf.top t])⟩

lemma Weak.short (hf : Weak f) (h : s ≤ t) : area f t - area f s ≤ t-s := by
  linarith [hf.upper h, mul_le_mul_of_nonneg_left (hf.top t) (sub_nonneg.mpr h)]

lemma Weak.avg (hf : Weak f) (a : ℝ) (ha : 0 ≤ a) (h : s ≤ t) :
    area f s - area f (s-a) ≤ area f t - area f (t-a) := by
  rcases le_total (t-a) s with hs|hs
  · linarith [hf.lower h, hf.upper (show s-a ≤ t-a by linarith),
      mul_le_mul_of_nonneg_left (hf.mono hs) (sub_nonneg.mpr h)]
  · linarith [hf.lower (show t-a ≤ t by linarith),
      hf.upper (show s-a ≤ s by linarith), mul_le_mul_of_nonneg_left (hf.mono hs) ha]

lemma unit_mul (m : Market) (hl : UnitSeg l) :
    0 ≤ m.p*l ∧ m.p*l ≤ 1 ∧ 0 ≤ drift m l ∧ drift m l ≤ 1 := by
  refine ⟨mul_nonneg m.pn hl.1,(mul_le_of_le_one_right m.pn hl.2).trans m.pl,
    (drift_pos m hl.2).le,?_⟩
  unfold drift
  linarith [m.pl, mul_nonneg m.pn (mul_nonneg m.bn hl.1)]

lemma budget_step (m : Market) (hl : UnitSeg l) (h : s ≤ t) :
    -(t-s) ≤ budget m l t - budget m l s ∧ budget m l t - budget m l s ≤ t-s := by
  obtain ⟨h1,h2,h3,h4⟩ := unit_mul m hl
  have hm : min t 1 - min s 1 ≤ t-s := by
    rcases le_total s 1 with e|e
    · rw [min_eq_left e]
      linarith [min_le_left t 1]
    · rw [min_eq_right e]
      linarith [min_le_right t 1]
  have hx : max 0 (t-1) - max 0 (s-1) ≤ t-s := by
    rcases le_total 0 (t-1) with e|e
    · rw [max_eq_right e]
      linarith [le_max_right 0 (s-1)]
    · rw [max_eq_left e]
      linarith [le_max_left 0 (s-1)]
  have hn := sub_nonneg.mpr (min_le_min h (le_refl (1:ℝ)))
  have ho := sub_nonneg.mpr (max_le_max (le_refl (0:ℝ)) (sub_le_sub_right h 1))
  unfold budget
  constructor <;> linarith [mul_nonneg h1 hn,mul_nonneg h3 ho,
    mul_le_mul_of_nonneg_right h2 hn,mul_le_mul_of_nonneg_right h4 ho]

lemma gain_step (m : Market) (hf : Weak f) (hl : UnitSeg l)
    (ha : 0 ≤ a) (h : s ≤ t) :
    -(t-s) ≤ gain m l f t a - gain m l f s a ∧
    gain m l f t a - gain m l f s a ≤ 3*(t-s) := by
  have hb := budget_step m hl h
  have ht := weak_tail m hf
  unfold gain
  constructor
  · linarith [hf.avg _ ha h,ht.area_mono (sub_le_sub_right h 1)]
  · linarith [hf.short h,hf.area_mono (sub_le_sub_right h a),ht.short (sub_le_sub_right h 1)]

lemma gain_length (m : Market) (hf : Weak f) (l t : ℝ) (h : a ≤ b) :
    0 ≤ gain m l f t b - gain m l f t a ∧
    gain m l f t b - gain m l f t a ≤ 2*(b-a) := by
  have he := show t-b ≤ t-a by linarith
  unfold gain
  constructor
  · linarith [hf.area_mono he,mul_nonneg m.pn (sub_nonneg.mpr h)]
  · linarith [hf.short he,mul_le_mul_of_nonneg_right m.pl (sub_nonneg.mpr h)]

lemma gain_zero (m : Market) (hf : Weak f) (l : ℝ) (ha : 0 ≤ a) :
    gain m l f 0 a = m.p*(a-1) := by
  rw [gain,budget_left _ _ zero_le_one,hf.area_zero _ le_rfl,
    hf.area_zero _ (by linarith),(cum_tail m hf.toCumulative).area_zero _ (by linarith)]
  ring

def Lip (f : Fn) (a b k : ℝ) : Prop :=
  ∀ x y, a ≤ x → x ≤ y → y ≤ b →
    -(k*(y-x)) ≤ f y-f x ∧ f y-f x ≤ k*(y-x)

lemma Lip.near {k : ℝ} (h : Lip f a b k) (hk : 0 < k) : NearOn f a b := by
  intro x ax xb ε he
  refine ⟨ε/k,div_pos he hk,?_⟩
  intro y ay yb lo hi
  rcases le_total x y with hxy|hxy
  · have := h x y ax hxy yb
    have := (le_div_iff₀ hk).mp (show y-x ≤ ε/k by linarith)
    constructor <;> linarith
  · have := h y x ay hxy xb
    have := (le_div_iff₀ hk).mp (show x-y ≤ ε/k by linarith)
    constructor <;> linarith

lemma peak_pair (hs : 0 ≤ t) (hh : h ≤ 1) (w : ℝ → Fn)
    (len : ∀ s, 0 ≤ s → s ≤ t → Lip (w s) h 1 3)
    (tim : ∀ a, h ≤ a → a ≤ 1 → Lip (fun s => w s a) 0 t 3) :
    ∃ s a, 0 ≤ s ∧ s ≤ t ∧ h ≤ a ∧ a ≤ 1 ∧
      ∀ z b, 0 ≤ z → z ≤ t → h ≤ b → b ≤ 1 → w z b ≤ w s a := by
  have ex : ∀ s, ∃ a, 0 ≤ s → s ≤ t → h ≤ a ∧ a ≤ 1 ∧
      ∀ b, h ≤ b → b ≤ 1 → w s b ≤ w s a := by
    intro s
    by_cases ok : 0 ≤ s ∧ s ≤ t
    · obtain ⟨a,ha⟩ := peak_on hh ((len _ ok.1 ok.2).near (by norm_num))
      exact ⟨a,fun _ _ => ha⟩
    exact ⟨h,fun s0 st => (ok ⟨s0,st⟩).elim⟩
  let A := fun s => (ex s).choose
  have good : ∀ s, 0 ≤ s → s ≤ t → h ≤ A s ∧ A s ≤ 1 ∧
      ∀ b, h ≤ b → b ≤ 1 → w s b ≤ w s (A s) := fun s => (ex s).choose_spec
  have lp : Lip (fun s => w s (A s)) 0 t 3 := by
    intro x y x0 xy yt
    obtain ⟨hx,x1,mx⟩ := good x x0 (xy.trans yt)
    obtain ⟨hy,y1,my'⟩ := good y (x0.trans xy) yt
    constructor
    · linarith [(tim _ hx x1 x y x0 xy yt).1,my' _ hx x1]
    · linarith [(tim _ hy y1 x y x0 xy yt).2,mx _ hy y1]
  obtain ⟨s,s0,st,ma⟩ := peak_on hs (lp.near (by norm_num))
  have ha := good s s0 st
  exact ⟨s,A s,s0,st,ha.1,ha.2.1,fun z b z0 zt hb b1 =>
    ((good z z0 zt).2.2 b hb b1).trans (ma z z0 zt)⟩

end Card
