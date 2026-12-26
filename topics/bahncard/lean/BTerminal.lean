import BGrowth

/-! There is a uniform decision time, although an actual overshoot
can take arbitrarily long when the parameter approaches its root. -/
noncomputable section
namespace Card
variable {m : Market} {f : Fn} {h l a b s t r x y : ℝ} {N : ℕ}

def Horizon (m : Market) (N : ℕ) : Prop := 1 < N * (m.p*(1-m.b))

lemma horizon_exists (m : Market) : ∃ N, Horizon m N := by
  have hp := mul_pos m.pp (sub_pos.mpr m.bl)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(m.p*(1-m.b)))
  exact ⟨N,(div_lt_iff₀ hp).mp hN⟩

lemma Horizon.one (hw : Horizon m N) : 1 ≤ (N:ℝ) := by
  have lo : m.p*(1-m.b) ≤ 1 := by linarith [m.pl,mul_pos m.pp m.bp]
  unfold Horizon at hw
  linarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) N)]

lemma Horizon.stops (hw : Horizon m N) (hf : Law f) (hl : UnitSeg l)
    (small : f N ≤ limit m l) : ∃ s : ℝ, s ≤ N ∧ Quiet m l f s := by
  by_contra neg
  have base : m.p*(1-m.b) ≤ drift m l := by
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_of_le_one_right m.bn hl.2) _) m.pn
  have step : ∀ n : ℕ, n ≤ N → n * (m.p*(1-m.b)) ≤ f n := by
    intro n
    induction n with
    | zero => intro _; simp [hf.at0]
    | succ n ih =>
      intro hn
      have le : (n:ℝ)+1 ≤ N := by simpa using (Nat.cast_le (α := ℝ)).mpr hn
      have gt : drift m l < f (n+1) - min (f (n+1-1)) (1-m.p) :=
        lt_of_not_ge fun bad => neg ⟨(n:ℝ)+1,le,le_add_of_nonneg_left (Nat.cast_nonneg n),bad⟩
      rw [add_sub_cancel_right] at gt
      have prev := ih (Nat.le_of_succ_le hn)
      rw [Nat.cast_add_one]
      rcases le_total (f n) (1-m.p) with h|h
      · rw [min_eq_left h] at gt
        linarith
      · rw [min_eq_right h] at gt
        rw [limit_eq] at small
        linarith [hf.mono le]
  exact (not_lt_of_ge ((step N le_rfl).trans (hf.top _))) hw

lemma limit_lt (m : Market) (hp : 0 < l) : limit m l < 1 := by
  unfold limit
  linarith [mul_pos (mul_pos m.bp m.pp) hp]

lemma limit_pos (m : Market) (hl : l ≤ 1) : 0 < limit m l := by
  rw [limit_eq]
  linarith [m.pl,drift_pos m hl]

lemma Path.eventually_hit (hf : Path m h l f) (hh : lengths h) (hl : UnitSeg l)
    (ht : 0 ≤ t) (above : limit m l < f t) : ∃ y, t ≤ y ∧ f y = 1 := by
  let s := t+1
  let d := f t - limit m l
  let w := gain m l f s 1
  have hp : 0 < d := sub_pos.mpr above
  obtain ⟨n,hn⟩ := exists_nat_gt ((1-w)/d)
  let y := s + n
  have sy : s ≤ y := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have h1 : 1 ≤ s := by unfold s; linarith
  have ty : t ≤ y := by unfold s at sy; linarith
  refine ⟨y,ty,?_⟩
  rcases (hf.top y).eq_or_lt with eq|lt
  · exact eq
  have b1 := hf.cap y (ht.trans ty) lt 1 hh.2 le_rfl
  have b2 := one_lower (m := m) (l := l) (hf.law hh hl) h1 sy
  have b3 : d ≤ f s - min (f (y-1)) (1-m.p) - drift m l := by
    rw [show d = f t-limit m l from rfl,limit_eq]
    linarith [hf.mono (show t ≤ s by unfold s; linarith),min_le_right (f (y-1)) (1-m.p)]
  have b4 := mul_le_mul_of_nonneg_left b3 (sub_nonneg.mpr sy)
  have b5 := (div_lt_iff₀ hp).mp hn
  change 1-gain m l f s 1 < (n:ℝ)*d at b5
  rw [show y - s = (n:ℝ) by unfold y;ring] at b2 b4
  linarith

structure Landed (m : Market) (l : ℝ) (f : Fn) (r : ℝ) : Prop where
  law : Law f
  pos : 0 < r
  pre : Rising m l f r
  stop : f r = 1 ∨ Quiet m l f r
  flat : ∀ t, r ≤ t → f t = f r

lemma Path.land (hf : Path m h l f) (hh : Safe m h) (hl : UnitSeg l)
    (hp : 0 < l) (hw : Horizon m N) : ∃ r, Landed m l f r := by
  have law := hf.law hh.1 hl
  have n0 : 0 ≤ (N:ℝ) := zero_le_one.trans hw.one
  have ev : ∃ t, 0 ≤ t ∧ (f t = 1 ∨ Quiet m l f t) := by
    rcases le_or_gt (f N) (limit m l) with le|gt
    · obtain ⟨s,_,q⟩ := hw.stops law hl le
      exact ⟨s,zero_le_one.trans q.1,Or.inr q⟩
    obtain ⟨t,nt,eq⟩ := hf.eventually_hit hh.1 hl n0 gt
    exact ⟨t,n0.trans nt,.inl eq⟩
  obtain ⟨t,ht,stop⟩ := ev
  obtain ⟨r,a,rt,eq,prev,H⟩ := hf.first hh.1 hl ht
  have end' : f r = 1 ∨ Quiet m l f r := by
    rcases stop with hit|q
    · exact .inl (eq.trans hit)
    right
    have lt := (eq.trans_le q.bound).trans_lt (limit_lt m hp)
    rcases rt.eq_or_lt with er|er
    · exact er.symm ▸ q
    exact Classical.byContradiction fun no => (H.grow hf hh hl hp no lt er).ne eq
  have rp : 0 < r := by
    rcases end' with hit|q
    · exact lt_of_not_ge fun nr => by linarith [law.zero r nr]
    · exact zero_lt_one.trans_le q.1
  refine ⟨r,law,rp,hf.rise hh hl hp rp.le prev,end',?_⟩
  intro x rx
  rcases end' with hit|q
  · exact le_antisymm ((hf.top x).trans_eq hit.symm) (hf.mono rx)
  · exact hf.freeze hl hh.1 q rx

lemma Landed.by_horizon (H : Landed m l f r) (hw : Horizon m N) (hl : UnitSeg l)
    (le : f N ≤ limit m l) : r ≤ N := by
  obtain ⟨s,sn,q⟩ := hw.stops H.law hl le
  exact le_of_not_gt fun rn => H.pre.live s (zero_le_one.trans q.1) (sn.trans_lt rn) q

lemma Landed.detect (H : Landed m l f r) (hw : Horizon m N) (hl : UnitSeg l) :
    f r = f N ∨ (limit m l < f N ∧ f r = 1) := by
  rcases le_or_gt (f N) (limit m l) with le|gt
  · exact .inl (H.flat _ (H.by_horizon hw hl le)).symm
  right
  refine ⟨gt,?_⟩
  rcases H.stop with hit|q
  · exact hit
  have cmp : f N ≤ f r := by
    rcases le_total (N:ℝ) r with nr|nr
    · exact H.law.mono nr
    · exact (H.flat _ nr).le
  exact (gt.not_ge (cmp.trans q.bound)).elim

end Card
