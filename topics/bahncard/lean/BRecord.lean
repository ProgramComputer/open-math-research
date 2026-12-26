import BPath

/-! A monotone construction by the pointwise supremum of subsolutions. -/
noncomputable section
namespace Card
variable {m : Market} {f g : Fn} {h l a b s t x y u v : ℝ}

def FromHistory (m : Market) (h l : ℝ) (f : Fn) (t y : ℝ) : Prop :=
  ∃ s a, 0 ≤ s ∧ s ≤ t ∧ h ≤ a ∧ a ≤ 1 ∧ a*y ≤ gain m l f s a

structure Subpath (m : Market) (h l : ℝ) (f : Fn) : Prop extends Weak f where
  reach : ∀ t, 0 ≤ t → FromHistory m h l f t (f t)

structure Path (m : Market) (h l : ℝ) (f : Fn) : Prop extends Subpath m h l f where
  cap : ∀ t, 0 ≤ t → f t < 1 → ∀ a, h ≤ a → a ≤ 1 → gain m l f t a ≤ a*f t

def lengths (h : ℝ) : Prop := 0 < h ∧ h ≤ 1

lemma gain_mono (m : Market) (l : ℝ) (hf : Weak f) (hg : Weak g)
    (d : ∀ x, x ≤ t → f x ≤ g x) (ha : 0 ≤ a) :
    gain m l f t a ≤ gain m l g t a := by
  have e := inc_le hf.toCumulative hg.toCumulative (show t-a ≤ t by linarith) 0
    (fun x _ xt => (d _ xt).trans (le_of_eq (add_zero _).symm))
  have b := tail_step0 m hf hg d
  unfold gain
  linarith
where
  tail_step0 (m : Market) (hf : Weak f) (hg : Weak g) (d : ∀ x, x ≤ t → f x ≤ g x) :
      area (tail m f) (t-1) ≤ area (tail m g) (t-1) := by
    have cf := weak_tail m hf
    have cg := weak_tail m hg
    rcases le_total (t-1) 0 with k|k
    · rw [cf.area_zero _ k,cg.area_zero _ k]
    have e := inc_le cf.toCumulative cg.toCumulative k 0 (by
      intro x _ xt
      rw [add_zero]
      exact max_le_max le_rfl (sub_le_sub_right (d x (by linarith)) _))
    rw [cf.area_zero 0 le_rfl,cg.area_zero 0 le_rfl] at e
    linarith

def path (m : Market) (h l : ℝ) (t : ℝ) :=
  sSup {y | ∃ f, Subpath m h l f ∧ f t = y}

lemma path_bd (m : Market) (h l t : ℝ) :
    BddAbove {y | ∃ f, Subpath m h l f ∧ f t = y} := by
  refine ⟨1,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact hf.top t

lemma path_ne (m : Market) (hh : lengths h) (l t : ℝ) :
    {y | ∃ f, Subpath m h l f ∧ f t = y}.Nonempty := by
  have w : Weak (fun _ => 0) := ⟨⟨fun _ _ _ => le_rfl, fun _ _ => rfl⟩,fun _ => zero_le_one⟩
  refine ⟨0,fun _ => 0,⟨w,?_⟩,rfl⟩
  intro x hx
  exact ⟨0,1,le_rfl,hx,hh.2,le_rfl,by rw [gain_zero m w l zero_le_one]; linarith⟩

lemma Subpath.le_path (hf : Subpath m h l f) (t : ℝ) : f t ≤ path m h l t :=
  le_csSup (path_bd m h l t) ⟨f,hf,rfl⟩

lemma path_le (hh : lengths h) (e : ∀ g, Subpath m h l g → g t ≤ y) :
    path m h l t ≤ y := by
  apply csSup_le (path_ne m hh l t)
  rintro _ ⟨g,hg,rfl⟩
  exact e g hg

lemma path_weak (m : Market) (hh : lengths h) (l : ℝ) : Weak (path m h l) := by
  have mon : Monotone (path m h l) := fun _ y xy =>
    path_le hh fun _ hf => (hf.mono xy).trans (hf.le_path y)
  refine ⟨⟨mon,?_⟩,fun _ => path_le hh fun _ hf => hf.top _⟩
  intro t ht
  obtain ⟨_,f,hf,rfl⟩ := path_ne m hh l t
  exact le_antisymm (path_le hh fun _ hg => (hg.zero _ ht).le)
    ((hf.zero _ ht).ge.trans (hf.le_path _))

lemma path_sub (m : Market) (hh : lengths h) (hl : UnitSeg l) :
    Subpath m h l (path m h l) := by
  let f := path m h l
  have hf : Weak f := path_weak m hh l
  refine ⟨hf,?_⟩
  intro t ht
  let w := fun s a => gain m l f s a - a*f t
  have len : ∀ s, 0 ≤ s → s ≤ t → Lip (w s) h 1 3 := by
    intro s _ _ a b _ ab _
    have d := gain_length m hf l s ab
    unfold w
    constructor <;> linarith [mul_nonneg (sub_nonneg.mpr ab) (hf.nn t),
      mul_le_mul_of_nonneg_left (hf.top t) (sub_nonneg.mpr ab)]
  have tim : ∀ a, h ≤ a → a ≤ 1 → Lip (fun s => w s a) 0 t 3 := by
    intro a ha _ x y _ xy _
    have d := gain_step m hf hl (hh.1.le.trans ha) xy
    unfold w
    constructor <;> linarith
  obtain ⟨s,a,hs,st,ha,a1,peak⟩ := peak_pair ht hh.2 w len tim
  refine ⟨s,a,hs,st,ha,a1,?_⟩
  change a*f t ≤ gain m l f s a
  have bd : f t ≤ f t + w s a := by
    apply path_le hh
    intro g hg
    obtain ⟨x,b,hx,xt,hb,b1,hg'⟩ := hg.reach t ht
    have d := peak x b hx xt hb b1
    have ub : g t ≤ f t := hg.le_path t
    have c := gain_mono m l hg.toWeak hf (t := x) (fun z _ => hg.le_path z) (hh.1.le.trans hb)
    unfold w at *
    linarith [mul_nonneg (sub_nonneg.mpr b1) (sub_nonneg.mpr ub)]
  unfold w at bd
  linarith

lemma path_spec (m : Market) (hh : lengths h) (hl : UnitSeg l) :
    Path m h l (path m h l) := by
  let f := path m h l
  have hf : Subpath m h l f := path_sub m hh hl
  refine ⟨hf,?_⟩
  intro t ht ft a ha a1
  change f t < 1 at ft
  change gain m l f t a ≤ a*f t
  have ap := hh.1.trans_le ha
  by_contra! bad
  have tp : 0 < t := by
    rcases ht.eq_or_lt with rfl|lt
    · rw [gain_zero m hf.toWeak l ap.le,hf.zero _ le_rfl] at bad
      linarith [mul_nonpos_of_nonneg_of_nonpos m.pn (sub_nonpos.mpr a1)]
    exact lt
  let y := min 1 (gain m l f t a / a)
  have yr : a*y ≤ gain m l f t a := (le_div_iff₀' ap).mp (min_le_right _ _)
  have fy : f t < y := lt_min ft ((lt_div_iff₀' ap).mpr bad)
  let g := fun x => if t ≤ x then max (f x) y else f x
  have fg : ∀ x, f x ≤ g x := by
    intro x
    unfold g
    split
    · exact le_max_left _ _
    · exact le_rfl
  have hg : Weak g := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro x z xz
      unfold g
      split
      · rename_i tx
        rw [ite_eq_left (tx.trans xz)]
        exact max_le_max (hf.mono xz) le_rfl
      · exact (hf.mono xz).trans (fg z)
    · intro x hx
      simp only [g,ite_eq_right (show ¬ t ≤ x by linarith),hf.zero _ hx]
    · intro x
      unfold g
      split
      · exact max_le (hf.top _) (min_le_left _ _)
      · exact hf.top _
  have sub : Subpath m h l g := by
    refine ⟨hg,?_⟩
    intro x hx
    by_cases ok : g x ≤ f x
    · obtain ⟨s,b,hs,sx,hb,b1,reach⟩ := hf.reach x hx
      have bp := hh.1.le.trans hb
      exact ⟨s,b,hs,sx,hb,b1,(mul_le_mul_of_nonneg_left ok bp).trans
        (reach.trans (gain_mono m l hf.toWeak hg (fun z _ => fg z) bp))⟩
    · have tx : t ≤ x := le_of_not_gt fun xt =>
        ok (by simp only [g,ite_eq_right xt.not_ge,le_refl])
      have gy : g x ≤ y := by
        rw [show g x = max (f x) y by simp only [g,ite_eq_left tx]] at ok ⊢
        exact max_le (le_of_not_ge (fun yx => ok (max_le le_rfl yx))) le_rfl
      exact ⟨t,a,ht,tx,ha,a1,(mul_le_mul_of_nonneg_left gy ap.le).trans
        (yr.trans (gain_mono m l hf.toWeak hg (fun z _ => fg z) ap.le))⟩
  have gt : g t ≤ f t := sub.le_path t
  rw [show g t = max (f t) y by simp [g]] at gt
  exact fy.not_ge ((le_max_right _ _).trans gt)

end Card
