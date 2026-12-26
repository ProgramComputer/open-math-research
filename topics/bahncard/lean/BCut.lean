import BBill

/-! The minimizing bill length and the normalized equal-cost condition. -/
noncomputable section
namespace Card
variable {m : Market} {a b l s t : ℝ} {f g : Fn}

def EqualAt (m : Market) (l : ℝ) (f : Fn) (t : ℝ) : Prop :=
  ∀ a, Cut m f t a → cost m f t a = budget m l t

lemma cut_one (h : f t - f (t-1) ≤ m.p) : Cut m f t 1 :=
  ⟨zero_le_one,le_rfl,fun h => (lt_irrefl _ h).elim,h⟩

lemma cut_exists (m : Market) (hf : Law f) (t : ℝ) : ∃ a, Cut m f t a := by
  rcases le_or_gt (f t-f (t-1)) m.p with h|h
  · exact ⟨1,cut_one h⟩
  obtain ⟨x,hx,xt,eq,_⟩ := first_level (z := f t-m.p) (a := t-1) (b := t)
    (by linarith) (near_all hf.cont) (by linarith) (by linarith [m.pp])
  have ht : f t - f (t-(t-x)) = m.p := by rw [sub_sub_cancel,eq]; ring
  exact ⟨t-x,sub_nonneg.mpr xt,by linarith,fun _ => ht.ge,ht.le⟩

lemma Cut.pos (h : Cut m f t a) : 0 < a := by
  rcases h.nn.eq_or_lt with e|e
  · subst a
    have hu := h.left zero_lt_one
    rw [sub_zero] at hu
    linarith [m.pp]
  exact e

lemma Cut.minimal (hf : Law f) (h : Cut m f t a) (hb : b ≤ 1) :
    cost m f t a ≤ cost m f t b := by
  unfold cost
  rcases lt_or_ge a b with ab|ab
  · linarith [hf.cum.upper (show t-b ≤ t-a by linarith),
      mul_le_mul_of_nonneg_left (h.left (ab.trans_le hb)) (sub_nonneg.mpr ab.le)]
  · linarith [hf.cum.lower (show t-a ≤ t-b by linarith),
      mul_le_mul_of_nonneg_left h.right (sub_nonneg.mpr ab)]

lemma Cut.same (hf : Law f) (h : Cut m f t a) (hh : Cut m f t b) :
    cost m f t a = cost m f t b :=
  le_antisymm (h.minimal hf hh.le) (hh.minimal hf h.le)

lemma EqualAt.bill (hf : Law f) (h : ∀ t, 0 < t → EqualAt m l f t)
    {C T : ℝ} (hc : 0 < C) (ht : 0 < T) :
    risk m C T f = ratio m l * min T (C+m.b*T) := by
  obtain ⟨a,ha⟩ := cut_exists m hf (time m C T)
  rw [risk_cost hc ht hf ha,bench m hc l,h _ (time_pos m hc ht) _ ha]

lemma cost_nonneg (hf : Law f) (h : Cut m f t a) :
    -area (tail m f) (t-1) ≤ cost m f t a := by
  unfold cost
  linarith [hf.cum.upper (show t-a ≤ t by linarith [h.nn]),
    mul_nonneg m.pn (sub_nonneg.mpr h.le)]

lemma gap_eq (h : Cut m f t a) (h1 : m.p ≤ f t - f (t-1)) :
    f t - f (t-a) = m.p := by
  rcases h.le.eq_or_lt with e|e
  · exact le_antisymm h.right (by rwa [e])
  exact le_antisymm h.right (h.left e)

end Card
