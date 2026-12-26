import BTerminal

/-! Existence and sign separation by a terminal comparison. -/
noncomputable section
namespace Card
variable {m : Market} {f g : Fn} {h l a b s t r x y : ℝ} {N : ℕ}

lemma Interior.unit (hl : Interior l) : UnitSeg l := ⟨hl.1.le,hl.2.le⟩

lemma zeroPath (m : Market) (hh : lengths h) : Path m h 0 (fun _ => 0) := by
  have w : Weak (fun _ => 0) := ⟨⟨fun _ _ _ => le_rfl,fun _ _ => rfl⟩,fun _ => zero_le_one⟩
  refine ⟨⟨w,?_⟩,?_⟩
  · intro t ht
    exact ⟨0,1,le_rfl,ht,hh.2,le_rfl,by rw [gain_zero m w _ zero_le_one];linarith⟩
  intro t _ _ a _ a1
  have ht : tail m (fun _ => 0) = fun _ => 0 := by
    funext u
    exact max_eq_left (by linarith [m.pl])
  have z : ∀ x, area (fun _ => 0) x = 0 := by
    intro x
    rcases le_total x 0 with hx|hx
    · exact w.area_zero _ hx
    have := w.upper hx
    rw [w.area_zero 0 le_rfl] at this
    linarith [w.ann x]
  rw [gain,ht,z,z,z,budget]
  linarith [mul_nonneg (drift_pos m zero_le_one).le (le_max_left 0 (t-1)),
    mul_nonpos_of_nonneg_of_nonpos m.pn (sub_nonpos.mpr a1)]

lemma zero_param (m : Market) (hh : lengths h) (hn : 0 ≤ t) :
    path m h 0 t = 0 := by
  have hl : UnitSeg 0 := ⟨le_rfl,zero_le_one⟩
  have p := path_spec m hh hl
  have q := zeroPath m hh
  exact le_antisymm (comparison hh hn (p.law hh hl) (q.law hh hl)
    (p.lowerOn _) (q.upperOn _) le_rfl le_rfl) (p.nn _)

lemma one_no_equal (m : Market) (hf : Law f) : ¬ EqualAt m 1 f 1 := by
  intro sol
  obtain ⟨a,ha⟩ := cut_exists m hf 1
  obtain ⟨d,hd,hc⟩ := hf.cont 1 (m.p/2) (by linarith [m.pp])
  let b := min d 1
  have bp : 0 < b := lt_min hd zero_lt_one
  have bd : b ≤ d := min_le_left _ _
  have lb := (hc (1-b) (by linarith) (by linarith)).1
  have le := ha.minimal hf (show b ≤ 1 from min_le_right _ _)
  rw [sol a ha,budget_left _ _ le_rfl] at le
  unfold cost at le
  linarith [hf.cum.lower (show 1-b ≤ 1 by linarith), (cum_tail m hf.cum).ann (1-1),
    mul_le_mul_of_nonneg_left lb bp.le,mul_pos bp m.pp]

lemma one_param (m : Market) (hh : Safe m h) (hn : 1 ≤ t) :
    path m h 1 t = 1 := by
  have hl : UnitSeg 1 := ⟨zero_le_one,le_rfl⟩
  have p := path_spec m hh.1 hl
  have law := p.law hh.1 hl
  obtain ⟨s,a,st,eq,_,H⟩ := p.first hh.1 hl zero_le_one
  rcases (p.top s).eq_or_lt with e|e
  · exact le_antisymm (p.top _) (e.ge.trans (p.mono (st.trans hn)))
  rcases st.eq_or_lt with es|es
  · subst s
    exact (one_no_equal m law (H.exact p hl hh).2).elim
  exact ((H.grow p hh hl zero_lt_one (fun q => es.not_ge q.1) e es).ne eq).elim

def gap (m : Market) (h t x : ℝ) := path m h x t - limit m x

lemma gap_inc (m : Market) (hh : lengths h) (ht : 0 ≤ t)
    (hx : UnitSeg x) (hy : UnitSeg y) (xy : x < y) :
    gap m h t x < gap m h t y := by
  unfold gap limit
  linarith [path_mono m hh ht hx hy xy.le,
    mul_lt_mul_of_pos_left xy (mul_pos m.bp m.pp)]

lemma gap_near (m : Market) (hh : lengths h) (ht : 0 ≤ t) :
    NearOn (gap m h t) 0 1 := by
  obtain ⟨k,hk,lip⟩ := path_lip m hh ht
  refine Lip.near (k := k+m.b*m.p) ?_ (add_pos hk (mul_pos m.bp m.pp))
  intro x y x0 xy y1
  unfold gap limit
  have h1 := lip x y x0 xy y1
  constructor <;> linarith [mul_nonneg (mul_nonneg m.bn m.pn) (sub_nonneg.mpr xy)]

structure Root (m : Market) (h : ℝ) (N : ℕ) (x : ℝ) : Prop where
  safe : Safe m h
  horizon : Horizon m N
  int : Interior x
  eq : path m h x N = limit m x

lemma root_exists (m : Market) (hh : Safe m h) (hw : Horizon m N) :
    ∃ x, Root m h N x := by
  have hn := zero_le_one.trans hw.one
  have left : gap m h N 0 < 0 := by
    rw [gap,zero_param m hh.1 hn]
    linarith [limit_pos m zero_le_one]
  have right : 0 < gap m h N 1 := by
    rw [gap,one_param m hh hw.one]
    linarith [limit_lt m zero_lt_one]
  obtain ⟨x,x0,x1,eq,_⟩ := first_level zero_le_one (gap_near m hh.1 hn) left.le right.le
  refine ⟨x,hh,hw,⟨?_,?_⟩,sub_eq_zero.mp eq⟩
  · exact lt_of_le_of_ne x0 (fun h => left.ne (h.symm ▸ eq))
  · exact lt_of_le_of_ne x1 (fun h => right.ne' (h ▸ eq))

lemma Root.classify (R : Root m h N x) (hl : Interior l)
    (H : Landed m l (path m h l) r) :
    (path m h l r = 1 ↔ x < l) ∧
    (path m h l r < limit m l ↔ l < x) ∧
    (path m h l r = limit m l ↔ l = x) := by
  have h0 := zero_le_one.trans R.horizon.one
  have h1 := limit_lt m hl.1
  have e := H.detect R.horizon hl.unit
  rcases lt_trichotomy l x with lt|eq|gt
  · have g := gap_inc m R.safe.1 h0 hl.unit R.int.unit lt
    unfold gap at g
    rw [R.eq] at g
    rcases e with e|e
    · exact ⟨iff_of_false (by linarith) lt.not_gt,iff_of_true (by linarith) lt,
        iff_of_false (by linarith) lt.ne⟩
    · linarith [e.1]
  · subst l
    have d := H.flat N (H.by_horizon R.horizon R.int.unit R.eq.le)
    have eq := d.symm.trans R.eq
    exact ⟨iff_of_false (by linarith) (lt_irrefl _),
      iff_of_false eq.not_lt (lt_irrefl _),iff_of_true eq rfl⟩
  · have g := gap_inc m R.safe.1 h0 R.int.unit hl.unit gt
    unfold gap at g
    rw [R.eq] at g
    have h2 : path m h l r = 1 := by
      rcases e with e|e
      · exact H.stop.resolve_right (fun q => by linarith [q.bound])
      exact e.2
    exact ⟨iff_of_true h2 gt,iff_of_false (by linarith) gt.not_gt,
      iff_of_false (by linarith) gt.ne'⟩

end Card
