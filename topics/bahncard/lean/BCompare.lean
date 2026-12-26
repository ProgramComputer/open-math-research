import BLength

/-! A causal comparison on successive intervals of length h/2. -/
noncomputable section
namespace Card
variable {m : Market} {f g : Fn} {h l a b s t x y u v w N d : ℝ}

def LowerOn (m : Market) (h l : ℝ) (f : Fn) (N : ℝ) : Prop :=
  ∀ t, 0 ≤ t → t ≤ N → FromHistory m h l f t (f t)

def UpperOn (m : Market) (h l : ℝ) (f : Fn) (N : ℝ) : Prop :=
  ∀ t, 0 ≤ t → t ≤ N → f t < 1 → ∀ a, h ≤ a → a ≤ 1 → gain m l f t a ≤ a*f t

lemma near_diff (hf : Law f) (hg : Law g) : NearOn (fun t => f t - g t) x y := by
  intro z _ _ ε hp
  obtain ⟨r,hr,h1⟩ := hf.cont z (ε/2) (by linarith)
  obtain ⟨q,hq,h2⟩ := hg.cont z (ε/2) (by linarith)
  refine ⟨min r q,lt_min hr hq,?_⟩
  intro u _ _ lo hi
  have := min_le_left r q
  have := min_le_right r q
  have := h1 u (by linarith) (by linarith)
  have := h2 u (by linarith) (by linarith)
  constructor <;> linarith

lemma avail_budget (m : Market) (hn : 0 ≤ t) (ht : t ≤ N)
    (hd : 0 ≤ d) (hl : l-u ≤ d) :
    budget m l t - budget m u t ≤ (1+N)*d := by
  have hv : 0 ≤ min t 1 := le_min hn zero_le_one
  have hb := mul_nonneg m.pn hv
  have slope : m.p * min t 1 + m.p*m.b*max 0 (t-1) ≤ 1+N := by
    have hx : max 0 (t-1) ≤ N := max_le (hn.trans ht) (by linarith)
    have hp := (mul_le_of_le_one_right m.pn m.bl.le).trans m.pl
    linarith [mul_le_mul_of_nonneg_right hp (le_max_left 0 (t-1)),
      (mul_le_of_le_one_left hv m.pl).trans (min_le_right t 1)]
  have nn := add_nonneg hb (mul_nonneg (mul_nonneg m.pn m.bn) (le_max_left 0 (t-1)))
  unfold budget drift
  linarith [mul_le_mul_of_nonneg_left hl nn,mul_le_mul_of_nonneg_right slope hd]

lemma recent (hf : Law f) (hg : Law g)
    (uv : 0 ≤ u) (vv : 0 ≤ v) (hxy : x ≤ y) (ht : y-x ≤ 1) (hs : y ≤ s+h/2)
    (hh : lengths h)
    (prev : ∀ z, z ≤ s → f z ≤ g z + u)
    (all' : ∀ z, z ≤ y → f z ≤ g z + v) :
    area f y - area f x ≤ area g y - area g x + u + h/2*v := by
  have hp := hh.1
  rcases le_total y s with ys|ys
  · linarith [inc_le hf.cum hg.cum hxy u (fun z _ zy => prev z (zy.trans ys)),
      mul_le_mul_of_nonneg_right ht uv,mul_nonneg hp.le vv]
  rcases le_total s x with sx|sx
  · linarith [inc_le hf.cum hg.cum hxy v (fun z _ => all' z),
      mul_le_mul_of_nonneg_right (show y-x ≤ h/2 by linarith) vv]
  linarith [inc_le hf.cum hg.cum sx u (fun z _ => prev z),
    inc_le hf.cum hg.cum ys v (fun z _ => all' z),
    mul_le_mul_of_nonneg_right (show s-x ≤ 1 by linarith) uv,
    mul_le_mul_of_nonneg_right (show y-s ≤ h/2 by linarith) vv]

lemma gain_gap (hf : Law f) (hg : Law g) (hh : lengths h)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d) (lb : l-b ≤ d)
    (hn : 0 ≤ t) (ht : t ≤ N) (hs : t ≤ s+h/2) (ha : h ≤ a) (a1 : a ≤ 1)
    (prev : ∀ z, z ≤ s → f z ≤ g z + u)
    (all' : ∀ z, z ≤ t → f z ≤ g z + v) :
    gain m l f t a - gain m b g t a ≤ (1+N)*(d+u)+h/2*v := by
  have raw := recent hf hg hu hv (x := t-a) (by linarith [hh.1])
    (by linarith) hs hh prev all'
  have hp := avail_budget m hn ht hd lb
  have q : max 0 (t-1) ≤ N := max_le (hn.trans ht) (by linarith)
  have ht' := tail_step (m := m) (t := t) hg hf hu (fun z hz => prev z (by linarith [hh.2]))
  unfold gain
  linarith [mul_le_mul_of_nonneg_right q hu]

lemma compare_step (hf : Law f) (hg : Law g) (hh : lengths h) (hn : 0 ≤ N)
    (low : LowerOn m h l f N) (up : UpperOn m h b g N)
    (hu : 0 ≤ u) (hd : 0 ≤ d) (lb : l-b ≤ d)
    (prev : ∀ z, z ≤ s → z ≤ N → f z ≤ g z + u)
    (tx : t ≤ s+h/2) (ht : t ≤ N) :
    f t ≤ g t + 2*(1+N)*(d+u)/h := by
  have hp := hh.1
  have nn : 0 ≤ 2*(1+N)*(d+u)/h := by positivity
  rcases le_total t 0 with e|e
  · rw [hf.zero _ e,hg.zero _ e,zero_add]
    exact nn
  obtain ⟨x,hx,xt,peak⟩ := peak_on e (near_diff hf hg)
  have q := peak t e le_rfl
  rcases le_or_gt (f x) (g x) with fg|fg
  · linarith
  let v := f x - g x
  have vp : 0 < v := sub_pos.mpr fg
  obtain ⟨r,a,hr,rx,ha,a1,reach⟩ := low x hx (xt.trans ht)
  have rn := rx.trans (xt.trans ht)
  have u1 := up r hr rn (((hg.mono rx).trans_lt fg).trans_le (hf.top x)) a ha a1
  have gap := gain_gap (m := m) hf hg hh hu vp.le hd lb hr rn (by
    rcases le_total s N with le|le
    · rw [min_eq_left le]; linarith
    · rw [min_eq_right le]; linarith)
    ha a1 (s := min s N)
    (fun z hz => prev z (le_trans hz (min_le_left _ _)) (le_trans hz (min_le_right _ _)))
    (by
      intro z hz
      rcases le_total z 0 with h0|h0
      · rw [hf.zero _ h0,hg.zero _ h0,zero_add]
        exact vp.le
      · unfold v
        linarith [peak z h0 (hz.trans (rx.trans xt))])
  rw [← sub_le_iff_le_add',le_div_iff₀ hp]
  unfold v at gap
  linarith [mul_le_mul_of_nonneg_left (hg.mono rx) (hp.le.trans ha),
    mul_le_mul_of_nonneg_right ha vp.le,
    mul_le_mul_of_nonneg_right q hp.le]

lemma compare (m : Market) (hh : lengths h) (hn : 0 ≤ N) :
    ∃ k : ℝ, 0 < k ∧ ∀ f g, Law f → Law g → ∀ l b,
      LowerOn m h l f N → UpperOn m h b g N →
      ∀ d, 0 ≤ d → l-b ≤ d → ∀ t, t ≤ N → f t ≤ g t + k*d := by
  have hp := hh.1
  have aux : ∀ n : ℕ, ∃ k : ℝ, 0 < k ∧ ∀ f g, Law f → Law g → ∀ l b,
      LowerOn m h l f N → UpperOn m h b g N →
      ∀ d, 0 ≤ d → l-b ≤ d → ∀ t, t ≤ (n:ℝ)*(h/2) → t ≤ N → f t ≤ g t + k*d := by
    intro n
    induction n with
    | zero =>
      refine ⟨1,zero_lt_one,?_⟩
      intro f g hf hg l b _ _ d hd _ t ht _
      have h0 : t ≤ 0 := by simpa using ht
      simpa [hf.zero t h0,hg.zero t h0] using hd
    | succ n ih =>
      obtain ⟨k,hk,ind⟩ := ih
      refine ⟨2*(1+N)*(1+k)/h,by positivity,?_⟩
      intro f g hf hg l b low up d hd lb t ht tn
      rw [Nat.cast_add_one] at ht
      have rs := compare_step hf hg hh hn low up (mul_nonneg hk.le hd) hd lb
        (ind f g hf hg l b low up d hd lb) (t := t) (by linarith) tn
      rwa [show 2*(1+N)*(1+k)/h*d = 2*(1+N)*(d+k*d)/h by ring]
  obtain ⟨n,hn'⟩ := exists_nat_gt (N/(h/2))
  obtain ⟨k,hk,step⟩ := aux n
  have e := (div_lt_iff₀ (by linarith : 0 < h/2)).mp hn'
  exact ⟨k,hk,fun f g hf hg l b low up d hd lb t tn =>
    step f g hf hg l b low up d hd lb t (tn.trans e.le) tn⟩

lemma comparison (hh : lengths h) (hn : 0 ≤ N) (hf : Law f) (hg : Law g)
    (low : LowerOn m h l f N) (up : UpperOn m h b g N) (lb : l ≤ b)
    (ht : t ≤ N) : f t ≤ g t := by
  obtain ⟨k,_,cmp⟩ := compare m hh hn
  simpa using cmp f g hf hg l b low up 0 le_rfl (sub_nonpos.mpr lb) t ht

lemma Path.lowerOn (hf : Path m h l f) (N : ℝ) : LowerOn m h l f N :=
  fun t ht _ => hf.reach t ht

lemma Path.upperOn (hf : Path m h l f) (N : ℝ) : UpperOn m h l f N :=
  fun t ht _ => hf.cap t ht

lemma path_mono (m : Market) (hh : lengths h) (hn : 0 ≤ N)
    (hl : UnitSeg l) (hb : UnitSeg b) (lb : l ≤ b) :
    path m h l N ≤ path m h b N := by
  have p := path_spec m hh hl
  have q := path_spec m hh hb
  exact comparison hh hn (p.law hh hl) (q.law hh hb) (p.lowerOn _) (q.upperOn _) lb le_rfl

lemma path_lip (m : Market) (hh : lengths h) (hn : 0 ≤ N) :
    ∃ k, 0 < k ∧ Lip (fun x => path m h x N) 0 1 k := by
  obtain ⟨k,hk,cmp⟩ := compare m hh hn
  refine ⟨k,hk,?_⟩
  intro x y hx xy hy
  have px : UnitSeg x := ⟨hx,xy.trans hy⟩
  have py : UnitSeg y := ⟨hx.trans xy,hy⟩
  have p := path_spec m hh px
  have q := path_spec m hh py
  have hh' := cmp _ _ (q.law hh py) (p.law hh px) y x (q.lowerOn _) (p.upperOn _)
    (y-x) (sub_nonneg.mpr xy) le_rfl N le_rfl
  constructor <;> linarith [path_mono m hh hn px py xy,
    mul_nonneg hk.le (sub_nonneg.mpr xy)]

end Card
