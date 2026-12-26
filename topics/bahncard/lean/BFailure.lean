import BTilt

/-! Strict failure follows on any right continuation, even at a zero initial rate. -/
noncomputable section
namespace Card
variable {m : Market} {f g : Fn} {l r t : ℝ}

lemma Continues.high (ext : Continues m l f r g t) (hl : 0 < l) (one : f r = 1) :
    ∃ y, r < y ∧ y < t ∧ 1 < g y := by
  have gr : g r = 1 := (ext.2.1 r le_rfl).trans one
  obtain ⟨v,H,h⟩ := fast (ext.2.2.2 r le_rfl ext.1) hl (by linarith) (by
    intro _
    unfold drift
    linarith [min_le_right (g (r-1)) (1-m.p),mul_pos (mul_pos m.pp m.bp) hl])
  rw [← gr]
  exact H.up h ext.1

lemma Continues.near (ext : Continues m l f r g t) {u : ℝ} (_ru : r ≤ u) (ut : u ≤ t) :
    NearOn g r u := by
  intro x rx xu ε he
  obtain ⟨d,hd,k⟩ := ext.2.2.1 _ rx (xu.trans ut) ε he
  exact ⟨d,hd,fun y _ _ => k y⟩

lemma Continues.low (ext : Continues m l f r g t) (hl : 0 < l)
    (H : Shot m l f r) (low : f r < limit m l) :
    ∃ y, r < y ∧ y < t ∧ g y < g r := by
  have q : Quiet m l f r := H.stop.resolve_left (low.trans (limit_lt m hl)).ne
  have gap : drift m l < m.p := by
    unfold drift
    linarith [mul_pos (mul_pos m.pp m.bp) hl]
  have gr := ext.2.1 r le_rfl
  have gr' := ext.2.1 (r-1) (by linarith)
  have rt := ext.1
  obtain ⟨d,hd,hc⟩ := ext.2.2.1 r le_rfl rt.le _ (sub_pos.mpr gap)
  let b := min (min (r+d) (r+1/2)) ((r+t)/2)
  have rb : r < b := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have bd := (min_le_left (min (r+d) (r+1/2)) ((r+t)/2)).trans (min_le_left _ _)
  have bh : b ≤ r+1/2 := (min_le_left _ _).trans (min_le_right _ _)
  have bt : b < t := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have delayed : ∀ y, r ≤ y → y ≤ b → g (r-1) ≤ g (y-1) := by
    intro y ry yb
    rw [gr',ext.2.1 _ (by linarith)]
    exact H.law.mono (by linarith)
  have eq : ∀ y, r ≤ y → y < b →
      Rate g y (g y - min (g (y-1)) (1-m.p) - drift m l) := by
    intro y ry yb
    apply slow (ext.2.2.2 y ry (yb.trans bt)) (q.1.trans ry)
    have hb : b ≤ r+d := bd
    linarith [(hc y (by linarith) (by linarith)).2,delayed y ry yb.le,
      q.2,min_le_left (f (r-1)) (1-m.p)]

  by_contra no
  have hold : ∀ y, r < y → y ≤ b → g y = g r := by
    obtain ⟨u,ru,ub,peak⟩ := peak_on rb.le (ext.near rb.le bt.le)
    have top : g u ≤ g r := by
      by_contra! lt
      have h := tilted (z := 3/2*(g u-g r)) ru (ext.near ru (ub.trans bt.le))
        (show (-1:ℝ) = 1 ∨ (-1:ℝ) = -1 from Or.inr rfl) (by
          intro y ry yu
          have yb := yu.trans_le ub
          refine ⟨_,eq y ry yb,?_⟩
          have cm := min_le_min (delayed y ry yb.le) (le_refl (1-m.p))
          rw [gr'] at cm
          linarith [peak y ry yb.le,q.2])
      linarith [mul_le_mul_of_nonneg_left (show u-r ≤ 1/2 by linarith) (sub_nonneg.mpr lt.le)]
    intro y ry yb
    exact le_antisymm ((peak y ry.le yb).trans top)
      (le_of_not_gt fun lt => no ⟨y,ry,yb.trans_lt bt,lt⟩)
  let y := (r+b)/2
  have ry : r < y := by unfold y;linarith
  have yb : y < b := by unfold y;linarith
  have rise := H.strict (r-1) (y-1) (by linarith [q.1]) (by linarith) (by linarith)
  have neg : g y - min (g (y-1)) (1-m.p) - drift m l < 0 := by
    rw [hold y ry yb.le,gr,ext.2.1 _ (by linarith)]
    rw [limit_eq] at low
    rcases le_total (f (y-1)) (1-m.p) with h|h
    · rw [min_eq_left h]
      linarith [q.2,min_le_left (f (r-1)) (1-m.p)]
    · rw [min_eq_right h]
      linarith
  obtain ⟨x,yx,xb,lt⟩ := (eq y ry.le yb).down neg yb
  rw [hold x (ry.trans yx) xb.le,hold y ry yb.le] at lt
  exact lt_irrefl _ lt

end Card
