import BCompare

/-! Once a nonpositive rate occurs, the running record stays constant. -/
noncomputable section
namespace Card
variable {m : Market} {f g : Fn} {h l a b s t x y u v : ℝ}

def Quiet (m : Market) (l : ℝ) (f : Fn) (s : ℝ) :=
  1 ≤ s ∧ f s - min (f (s-1)) (1-m.p) ≤ drift m l

def frozen (f : Fn) (s t : ℝ) := f (min t s)

lemma frozen_law (hf : Law f) (s : ℝ) : Law (frozen f s) := by
  refine ⟨fun _ _ xy => hf.mono (min_le_min xy le_rfl),
    fun t ht => hf.zero _ ((min_le_left _ _).trans ht),fun _ => hf.top _,?_⟩
  intro x ε he
  obtain ⟨d,hd,cont⟩ := hf.cont (min x s) ε he
  refine ⟨d,hd,?_⟩
  intro y lo hi
  apply cont
  · exact le_min (by linarith [min_le_left x s]) (by linarith [min_le_right x s])
  · rcases le_total x s with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans hi
    · rw [min_eq_right h]
      linarith [min_le_right y s]

lemma frozen_left (f : Fn) (h : t ≤ s) : frozen f s t = f t := by
  rw [frozen,min_eq_left h]

lemma frozen_right (f : Fn) (h : s ≤ t) : frozen f s t = f s := by
  rw [frozen,min_eq_right h]

lemma Quiet.bound (q : Quiet m l f s) : f s ≤ limit m l := by
  rw [limit_eq]
  linarith [q.2,min_le_right (f (s-1)) (1-m.p)]

lemma Quiet.cut (q : Quiet m l f s) (hl : 0 ≤ l) : Cut m f s 1 := by
  apply cut_one
  have h := q.2
  unfold drift at h
  linarith [min_le_left (f (s-1)) (1-m.p),mul_nonneg (mul_nonneg m.pn m.bn) hl]

lemma tail_sub (m : Market) (hf : Law f) (xy : x ≤ y) :
    area (tail m f) y - area (tail m f) x ≤
      area f y - area f x - (y-x)*min (f x) (1-m.p) := by
  have h1 := inc_le (cum_tail m hf.cum) hf.cum xy (-min (f x) (1-m.p)) (by
    intro z xz _
    apply max_le
    · linarith [min_le_left (f x) (1-m.p),hf.mono xz]
    · linarith [min_le_right (f x) (1-m.p)])
  linarith

lemma tail_add (m : Market) (hf : Law f) (xy : x ≤ y) :
    area f y - area f x - (y-x)*min (f y) (1-m.p) ≤
      area (tail m f) y - area (tail m f) x := by
  have h1 := inc_le hf.cum (cum_tail m hf.cum) xy (min (f y) (1-m.p)) (by
    intro z _ zy
    unfold tail
    rcases le_total (f y) (1-m.p) with h|h
    · rw [min_eq_left h]
      linarith [hf.mono zy,le_max_left 0 (f z-(1-m.p))]
    · rw [min_eq_right h]
      linarith [le_max_right 0 (f z-(1-m.p))])
  linarith

lemma one_upper (hf : Law f) (hs : 1 ≤ s) (st : s ≤ t) :
    gain m l f t 1 - gain m l f s 1 ≤
      (t-s)*(f t - min (f (s-1)) (1-m.p) - drift m l) := by
  unfold gain
  rw [budget_right _ _ hs,budget_right _ _ (hs.trans st)]
  linarith [tail_sub m hf (sub_le_sub_right st 1),hf.cum.upper st]

lemma one_lower (hf : Law f) (hs : 1 ≤ s) (st : s ≤ t) :
    (t-s)*(f s - min (f (t-1)) (1-m.p) - drift m l) ≤
    gain m l f t 1 - gain m l f s 1 := by
  unfold gain
  rw [budget_right _ _ hs,budget_right _ _ (hs.trans st)]
  linarith [tail_add m hf (sub_le_sub_right st 1),hf.cum.lower st]

lemma Quiet.stable (q : Quiet m l f s) (hf : Law f) (st : s ≤ t) :
    Quiet m l (frozen f s) t := by
  have hg := frozen_law hf s
  refine ⟨q.1.trans st,?_⟩
  rw [frozen_right _ st]
  have h := min_le_min (hg.mono (sub_le_sub_right st 1)) (le_refl (1-m.p))
  rw [frozen_left _ (show s-1 ≤ s by linarith)] at h
  linarith [q.2]

lemma Path.freeze (hf : Path m h l f) (hl : UnitSeg l) (hh : lengths h)
    (q : Quiet m l f s) (st : s ≤ t) : f t = f s := by
  have hs : 0 ≤ s := zero_le_one.trans q.1
  have law := hf.law hh hl
  let g := frozen f s
  have hg : Law g := frozen_law law s
  have gs : g s = f s := frozen_left _ le_rfl
  have easy : ∀ x, 0 ≤ x → x ≤ s → g x < 1 → ∀ a, h ≤ a → a ≤ 1 →
      gain m l g x a ≤ a*g x := by
    intro x hx xs xc a ha a1
    have e : g x = f x := frozen_left _ xs
    rw [e] at xc ⊢
    exact (gain_mono m l hg.weak hf.toWeak (fun _ _ => hf.mono (min_le_left _ _))
      (hh.1.le.trans ha)).trans (hf.cap _ hx xc _ ha a1)
  have high : UpperOn m h l g t := by
    intro x hx _ xc a ha a1
    rcases le_total x s with xs|xs
    · exact easy _ hx xs xc _ ha a1
    have ex : g x = f s := frozen_right _ xs
    have e1 := easy s hs le_rfl ((hg.mono xs).trans_lt xc) 1 hh.2 le_rfl
    have h1 := one_upper (m := m) (l := l) hg q.1 xs
    rw [show g (s-1) = f (s-1) from frozen_left _ (by linarith),ex] at h1
    have h2 : gain m l g x 1 ≤ g x := by
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr xs)
        (sub_nonpos.mpr q.2)]
    have h3 := ((q.stable law xs).cut hl.1).minimal hg a1
    change cost m g x 1 ≤ cost m g x a at h3
    rw [gain_cost] at h2 ⊢
    linarith
  have le := comparison hh (hs.trans st) law hg (hf.lowerOn _) high le_rfl le_rfl
  exact le_antisymm (le.trans_eq (frozen_right _ st)) (hf.mono st)

end Card
