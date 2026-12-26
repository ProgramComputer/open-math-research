import BFailure

/-! A global solution in the entire CDF class must give a first boundary trial. -/
noncomputable section
namespace Card
variable {m : Market} {l r t : ℝ} {f : Fn}

lemma global_bound (hf : Law f) (eq : ∀ u, 0 ≤ u → SystemAt m l f u)
    (hl : Interior l) (ht : 0 ≤ t) : f t ≤ limit m l := by
  by_contra! gt
  let d := (f t-limit m l)/2
  have hp : 0 < d := by unfold d;linarith
  let a := t+1
  let b := a+2/d
  have ab : a ≤ b := le_add_of_nonneg_right (div_pos (by norm_num) hp).le
  have step : ∀ u, a ≤ u → u < b → ∃ v, Rate f u v ∧ 0 < 1*v+(-d) := by
    intro u au _
    have low : 1 ≤ u := by unfold a at au;linarith
    have hi : 1-m.p < f (u-1) := by
      have cp := drift_pos m hl.2.le
      rw [limit_eq] at gt
      exact lt_of_lt_of_le (show 1-m.p < f t by linarith) (hf.mono (by unfold a at au;linarith))
    have sys := eq u (by linarith)
    rw [SystemAt,ite_eq_right low.not_gt,ite_eq_left hi] at sys
    refine ⟨_,sys,?_⟩
    unfold d
    unfold limit at *
    linarith [hf.mono (show t ≤ u by unfold a at au;linarith)]
  have hh := tilted ab (near_all hf.cont) (Or.inl rfl) step
  have e : d*(b-a)=2 := by
    unfold b
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hp.ne']
  linarith [hf.top b,hf.nn a]

lemma quiet_first (hf : Law f) (q : Quiet m l f t) :
    ∃ r, Quiet m l f r ∧ ∀ y, 1 ≤ y → y < r →
      drift m l < f y - min (f (y-1)) (1-m.p) := by
  let g := fun y => min (f (y-1)) (1-m.p) - f y
  have near : NearOn g 1 t := by
    intro x _ _ ε he
    obtain ⟨a,ha,A⟩ := hf.cont x (ε/2) (by linarith)
    obtain ⟨b,hb,B⟩ := hf.cont (x-1) (ε/2) (by linarith)
    refine ⟨min a b,lt_min ha hb,?_⟩
    intro y _ _ lo hi
    have := min_le_left a b
    have := min_le_right a b
    have ai := A y (by linarith [min_le_left a b]) (by linarith [min_le_left a b])
    have bi := B (y-1) (by linarith) (by linarith)
    dsimp [g]
    constructor
    · rw [le_sub_iff_add_le, le_min_iff]
      constructor <;> linarith [min_le_left (f (x-1)) (1-m.p),min_le_right (f (x-1)) (1-m.p)]
    · rw [sub_le_iff_le_add]
      rcases le_total (f (x-1)) (1-m.p) with le|le
      · rw [min_eq_left le]
        linarith [min_le_left (f (y-1)) (1-m.p)]
      · rw [min_eq_right le]
        linarith [min_le_right (f (y-1)) (1-m.p)]
  rcases le_total (-drift m l) (g 1) with pos|neg
  · exact ⟨1,⟨le_rfl,by unfold g at pos;linarith⟩,fun _ a b => False.elim (b.not_ge a)⟩
  obtain ⟨r,hr,_,e,first⟩ :=
    first_level q.1 near neg (show -drift m l ≤ g t by unfold g;linarith [q.2])
  refine ⟨r,⟨hr,by unfold g at e;linarith⟩,?_⟩
  intro y hy yr
  specialize first y hy yr
  unfold g at first
  linarith

lemma admissible_shot (hf : Law f) (eq : ∀ u, 0 ≤ u → SystemAt m l f u)
    (hl : Interior l) : ∃ r, Shot m l f r := by
  obtain ⟨N,hw⟩ := horizon_exists m
  obtain ⟨t,_,q⟩ := hw.stops hf hl.unit (global_bound hf eq hl (Nat.cast_nonneg N))
  obtain ⟨r,stop,live⟩ := quiet_first hf q
  refine ⟨r,hf,lt_of_lt_of_le zero_lt_one stop.1,?_,fun s hs _ => eq s hs,live,Or.inr stop⟩
  intro x y hx xy yr
  obtain ⟨v,H,hv⟩ := fast (eq x hx) hl.1 (hf.nn x) (fun h => live x h (xy.trans_le yr))
  obtain ⟨u,_,uy,lt⟩ := H.up hv xy
  exact lt.trans_le (hf.mono uy.le)

lemma valid_end (hf : Law f) (eq : ∀ u, 0 ≤ u → SystemAt m l f u)
    (hl : Interior l) : ∃ r, Shot m l f r ∧ f r = 1-m.b*m.p*l := by
  obtain ⟨r,H⟩ := admissible_shot hf eq hl
  refine ⟨r,H,le_antisymm (global_bound hf eq hl H.pos.le) ?_⟩
  by_contra! low
  have ext : Continues m l f r f (r+1) :=
    ⟨by linarith,fun _ _ => rfl,fun y _ _ => hf.cont y,
      fun y ry _ => eq y (H.pos.le.trans ry)⟩
  obtain ⟨u,ru,_,lt⟩ := ext.low hl.1 H low
  exact lt.not_ge (hf.mono ru.le)

end Card
