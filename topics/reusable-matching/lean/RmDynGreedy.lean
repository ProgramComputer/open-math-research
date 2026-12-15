import RmDynModel

noncomputable section
namespace Reuse.Instance
open scoped Classical
variable {V R : Type} {n : ℕ} [LinearOrder V] [Fintype R] (I : Instance V n)

def ready (P : Assign V n) (ω : Table V n) (v : V) (t : Fin n) : Prop :=
  I.compatible v t ∧ ¬ busy P ω v t

theorem greedy_rule (D : RankKit R) (r : V → R) (ω : Table V n) (v : V) (t : Fin n) :
    I.greedy D r ω v t ↔ I.ready (I.greedy D r) ω v t ∧
    ¬ ∃ w, D.before I.c r w v ∧ I.ready (I.greedy D r) ω w t := by
  simpa only [ready, busy, exists_prop] using iff_of_eq (greedy.eq_1 I D r ω v t)

theorem online (J : Instance V n) (D : RankKit R) (r : V → R)
    (ω η : Table V n) (t : Fin n) (hc : I.c = J.c)
    (hcpt : ∀ v s, s ≤ t → (I.compatible v s ↔ J.compatible v s))
    (hobs : ∀ v s, s < t → I.greedy D r ω v s → ω v s = η v s)
    (v : V) : I.greedy D r ω v t ↔ J.greedy D r η v t := by
  induction t using (measure (fun t : Fin n => t.val)).wf.induction generalizing v with
  | h t ih =>
    have he (w : V) : I.ready (I.greedy D r) ω w t ↔ J.ready (J.greedy D r) η w t := by
      refine and_congr (hcpt w t le_rfl) (not_congr ?_)
      have hh (s : Fin n) (hs : s < t) : I.greedy D r ω w s ↔ J.greedy D r η w s :=
        ih s hs (fun a b h => hcpt a b (h.trans hs.le))
          (fun a b h => hobs a b (h.trans hs)) w
      constructor
      · rintro ⟨s,hs,ha,hb⟩
        exact ⟨s,hs,(hh s hs).mp ha,by rwa [← hobs w s hs ha]⟩
      · rintro ⟨s,hs,ha,hb⟩
        have hw := (hh s hs).mpr ha
        exact ⟨s,hs,hw,by rwa [hobs w s hs hw]⟩
    rw [I.greedy_rule, J.greedy_rule]
    simp only [he, hc]

private theorem cmp {D : RankKit R} {r : V → R} {c : V → ℝ} {v w : V} (h : v ≠ w) :
    D.before c r v w ∨ D.before c r w v := by
  rcases lt_trichotomy (D.price c r v) (D.price c r w) with x|x|x
  · exact Or.inr (Or.inl x)
  · rcases lt_or_gt_of_ne h with y|y
    · exact Or.inl (Or.inr ⟨x,y⟩)
    · exact Or.inr (Or.inr ⟨x.symm,y⟩)
  · exact Or.inl (Or.inl x)

private theorem precedes {D : RankKit R} {r : V → R} {c : V → ℝ} {u v w : V}
    (h : D.before c r w v) (k : D.before c r v u) : D.before c r w u := by
  rcases h with h|⟨h,h'⟩ <;> rcases k with k|⟨k,k'⟩
  · exact Or.inl (k.trans h)
  · exact Or.inl (k ▸ h)
  · exact Or.inl (h.symm ▸ k)
  · exact Or.inr ⟨h.trans k,h'.trans k'⟩

private theorem before_ne {D : RankKit R} {r : V → R} {c : V → ℝ} {u v : V}
    (h : D.before c r v u) : v ≠ u := by
  rintro rfl
  simp [RankKit.before] at h

theorem greedy_valid (D : RankKit R) (r : V → R) : I.Valid (I.greedy D r) := by
  refine ⟨fun ω v t h => ((I.greedy_rule D r ω v t).mp h).1.1, ?_,
    fun ω v t h => ((I.greedy_rule D r ω v t).mp h).1.2,
    fun ω η t => I.online I D r ω η t rfl (fun _ _ _ => Iff.rfl)⟩
  intro ω v w t h k
  have a := (I.greedy_rule D r ω v t).mp h
  have b := (I.greedy_rule D r ω w t).mp k
  by_contra ne
  rcases cmp (D:=D) (r:=r) (c:=I.c) ne with l|l
  · exact b.2 ⟨v,l,a.1⟩
  · exact a.2 ⟨w,l,b.1⟩

/-- Changing the rank and duration row of u cannot affect a common predecessor. -/
theorem prefix_fixed (D : RankKit R) (r s : V → R) (ω η : Table V n) (u : V)
    (hr : ∀ w, w ≠ u → r w = s w) (hd : ∀ w, w ≠ u → ω w = η w)
    (v : V) (t : Fin n) (h : D.before I.c r v u) (k : D.before I.c s v u) :
    I.greedy D r ω v t ↔ I.greedy D s η v t := by
  induction t using (measure (fun t : Fin n => t.val)).wf.induction generalizing v with
  | h t ih =>
    have readyEq (w : V) (a : D.before I.c r w u) (b : D.before I.c s w u) :
        I.ready (I.greedy D r) ω w t ↔ I.ready (I.greedy D s) η w t := by
      refine and_congr Iff.rfl (not_congr ?_)
      constructor
      · rintro ⟨z,hz,ha,hb⟩
        exact ⟨z,hz,(ih z hz w a b).mp ha,by rwa [← hd w (before_ne a)]⟩
      · rintro ⟨z,hz,ha,hb⟩
        exact ⟨z,hz,(ih z hz w a b).mpr ha,by rwa [hd w (before_ne a)]⟩
    have hi (w : V) (hw : w ≠ u) : D.before I.c r w v ↔ D.before I.c s w v := by
      simp only [RankKit.before, RankKit.price, hr w hw, hr v (before_ne h)]
    rw [I.greedy_rule, I.greedy_rule D s]
    refine and_congr (readyEq v h k) (not_congr ?_)
    constructor
    · rintro ⟨w,hw,e⟩
      have wr := precedes hw h
      have ws := (hi w (before_ne wr)).mp hw
      exact ⟨w,ws,(readyEq w wr (precedes ws k)).mp e⟩
    · rintro ⟨w,hw,e⟩
      have ws := precedes hw k
      have wr := (hi w (before_ne ws)).mpr hw
      exact ⟨w,wr,(readyEq w (precedes wr h) ws).mpr e⟩

/-- If the request survives previous resources and is eligible, the scan fills it. -/
theorem scan_fills [Fintype V] (D : RankKit R) (r : V → R) (ω : Table V n) (v : V)
    (t : Fin n) (ok : I.ready (I.greedy D r) ω v t)
    (survives : ¬∃ w, D.before I.c r w v ∧ I.greedy D r ω w t) :
    I.greedy D r ω v t := by
  let S := Finset.univ.filter fun w => I.ready (I.greedy D r) ω w t
  have hmem (w : V) : w ∈ S ↔ I.ready (I.greedy D r) ω w t := by simp [S]
  obtain ⟨j,hj,hm⟩ := S.exists_max_image (D.price I.c r) ⟨v,(hmem v).mpr ok⟩
  let T := S.filter fun w => D.price I.c r w = D.price I.c r j
  obtain ⟨w,hw,hwmin⟩ := T.exists_min_image id ⟨j,Finset.mem_filter.mpr ⟨hj,rfl⟩⟩
  obtain ⟨hwS,hwj⟩ := Finset.mem_filter.mp hw
  have best : ¬∃ x, D.before I.c r x w ∧ I.ready (I.greedy D r) ω x t := by
    rintro ⟨x,hx,hcx⟩
    have hxS := (hmem x).mpr hcx
    rcases hx with hx|⟨hx,hxw⟩
    · exact (not_lt_of_ge (hm x hxS)) (hwj ▸ hx)
    · exact (not_lt_of_ge (hwmin x (Finset.mem_filter.mpr ⟨hxS, hx.trans hwj⟩))) hxw
  have take := (I.greedy_rule D r ω w t).mpr ⟨(hmem w).mp hwS,best⟩
  by_cases eq : w = v
  · exact eq ▸ take
  rcases cmp (D:=D) (r:=r) (c:=I.c) eq with h|h
  · exact False.elim (survives ⟨w,h,take⟩)
  · exact False.elim (best ⟨v,h,ok⟩)

end Reuse.Instance
