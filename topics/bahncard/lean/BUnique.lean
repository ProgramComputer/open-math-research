import BRate

/-! Uniqueness of each trial up to the first rejection or plateau. -/
noncomputable section
namespace Card
variable {m : Market} {f g : Fn} {h l a b s t r x y : ℝ}

lemma uniform_cut (m : Market) (hf : Law f) (hr : 0 ≤ r) :
    ∃ h, lengths h ∧ ∀ t, 0 ≤ t → t ≤ r → ∀ a, Cut m f t a → h ≤ a := by
  let P := fun u v => ∃ h, lengths h ∧ ∀ t, u ≤ t → t ≤ v → ∀ a, Cut m f t a → h ≤ a
  change P 0 r
  apply pieces hr
  · rintro u v w _ _ _ _ ⟨p,hp,lo⟩ ⟨q,hq,hi⟩
    refine ⟨min p q,⟨lt_min hp.1 hq.1,(min_le_left _ _).trans hp.2⟩,?_⟩
    intro t ut tw a ha
    rcases le_total t v with tv|tv
    · exact (min_le_left _ _).trans (lo t ut tv a ha)
    exact (min_le_right _ _).trans (hi t tv tw a ha)
  intro t _ _
  obtain ⟨d,hd,c⟩ := hf.cont t (m.p/3) (by linarith [m.pp])
  refine ⟨d/2,by linarith,?_⟩
  intro u v _ _ _ lo hi
  let k := min 1 (d/2)
  have k1 : k ≤ 1 := min_le_left _ _
  have kd : k ≤ d/2 := min_le_right _ _
  refine ⟨k,⟨lt_min zero_lt_one (by linarith),k1⟩,?_⟩
  intro x ux xv a ha
  by_contra! bad
  have g := ha.left (bad.trans_le k1)
  have hx := c x (by linarith) (by linarith)
  have hy := c (x-a) (by linarith) (by linarith [ha.nn])
  linarith [m.pp]

lemma Shot.lower (H : Shot m l f r) (hl : UnitSeg l) (sr : s ≤ r) (_hh : lengths h)
    (small : ∀ t, 0 ≤ t → t ≤ s → ∀ a, Cut m f t a → h ≤ a) : LowerOn m h l f s := by
  intro t ht ts
  obtain ⟨a,ha⟩ := cut_exists m H.law t
  refine ⟨t,a,ht,le_rfl,small t ht ts a ha,ha.le,?_⟩
  rw [gain_cost,H.eq hl ht (ts.trans sr) a ha]
  linarith

lemma Shot.upper (H : Shot m l f r) (hl : UnitSeg l) (sr : s ≤ r) (h : ℝ) :
    UpperOn m h l f s := by
  intro t ht ts _ b _ hb
  obtain ⟨a,ha⟩ := cut_exists m H.law t
  rw [gain_cost]
  linarith [ha.minimal H.law hb,H.eq hl ht (ts.trans sr) a ha]

lemma Shot.same (H : Shot m l f r) (I : Shot m l g t) (hl : UnitSeg l)
    (xr : x ≤ r) (xt : x ≤ t) : f x = g x := by
  have hp := lt_min H.pos I.pos
  obtain ⟨u,hu,up⟩ := uniform_cut m H.law hp.le
  obtain ⟨v,hv,vp⟩ := uniform_cut m I.law hp.le
  have xb := le_min xr xt
  exact le_antisymm
    (comparison hu hp.le H.law I.law (H.lower hl (min_le_left _ _) hu up)
      (I.upper hl (min_le_right _ _) u) le_rfl xb)
    (comparison hv hp.le I.law H.law (I.lower hl (min_le_right _ _) hv vp)
      (H.upper hl (min_le_left _ _) v) le_rfl xb)

lemma Shot.ends_le (H : Shot m l f r) (I : Shot m l g t) (hl : UnitSeg l) : r ≤ t := by
  by_contra! lt
  have eq := H.same I hl lt.le le_rfl
  rcases I.stop with hit|q
  · linarith [H.strict t r I.pos.le lt le_rfl,H.law.top r]
  have prev := H.same I hl (x := t-1) (by linarith) (by linarith)
  have bad := H.live _ q.1 lt
  rw [prev,eq] at bad
  exact bad.not_ge q.2

lemma Shot.terminal (H : Shot m l f r) (I : Shot m l g t) (hl : UnitSeg l) : f r = g t := by
  have eq := le_antisymm (H.ends_le I hl) (I.ends_le H hl)
  subst t
  exact H.same I hl le_rfl le_rfl

lemma Root.signal {N : ℕ} (R : Root m h N x) (hl : Interior l)
    (H : Shot m l f r) :
    (f r = 1 ↔ x < l) ∧ (f r < 1-m.b*m.p*l ↔ l < x) ∧
    (f r = 1-m.b*m.p*l ↔ l = x) := by
  obtain ⟨t,Q⟩ := (path_spec m R.safe.1 hl.unit).land R.safe hl.unit hl.1 R.horizon
  rw [H.terminal Q.shot hl.unit]
  exact R.classify hl Q

end Card
