import BSearch
import BDecision

/-! Strict derivative comparisons on a single closed interval. -/
noncomputable section
namespace Card
variable {m : Market} {f g : Fn} {w z a b x y l v r t : ℝ}

lemma Rate.up (H : Rate f x v) (hv : 0 < v) (xy : x < y) :
    ∃ u, x < u ∧ u < y ∧ f x < f u := by
  obtain ⟨d,hd,h⟩ := H (v/2) (by linarith)
  let u := min (x+d) ((x+y)/2)
  have xu : x < u := lt_min (by linarith) (by linarith)
  refine ⟨u,xu,lt_of_le_of_lt (min_le_right _ _) (by linarith),?_⟩
  linarith [(h u xu (min_le_left _ _)).1,mul_pos hv (sub_pos.mpr xu)]

lemma Rate.down (H : Rate f x v) (hv : v < 0) (xy : x < y) :
    ∃ u, x < u ∧ u < y ∧ f u < f x := by
  obtain ⟨d,hd,h⟩ := H (-v/2) (by linarith)
  let u := min (x+d) ((x+y)/2)
  have xu : x < u := lt_min (by linarith) (by linarith)
  refine ⟨u,xu,lt_of_le_of_lt (min_le_right _ _) (by linarith),?_⟩
  linarith [(h u xu (min_le_left _ _)).2,mul_neg_of_neg_of_pos hv (sub_pos.mpr xu)]

lemma tiltedNear (hf : NearOn f a b) (hw : w = 1 ∨ w = -1) (z : ℝ) :
    NearOn (fun y => w*f y+z*y) a b := by
  intro x ax xb ε he
  obtain ⟨d,hd,c⟩ := hf x ax xb (ε/2) (by linarith)
  let k := |z|+1
  have hp : 0 < k := by unfold k;linarith [abs_nonneg z]
  refine ⟨min d ((ε/2)/k),lt_min hd (div_pos (by linarith) hp),?_⟩
  intro y ay yb lo hi
  have := min_le_left d ((ε/2)/k)
  have h1 := c y ay yb (by linarith) (by linarith)
  have h2 : |y-x| ≤ (ε/2)/k := abs_le.mpr (by
    have := min_le_right d ((ε/2)/k)
    constructor <;> linarith)
  have h3 := (le_div_iff₀ hp).mp h2
  have h4 : |z*(y-x)| ≤ ε/2 := by
    rw [abs_mul,mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (show |z| ≤ k by unfold k;linarith)
      (abs_nonneg _)) h3
  have h5 := abs_le.mp h4
  rcases hw with rfl|rfl <;> constructor <;> linarith

lemma tilted (ab : a ≤ b) (hf : NearOn f a b) (hw : w = 1 ∨ w = -1)
    (hz : ∀ t, a ≤ t → t < b → ∃ v, Rate f t v ∧ 0 < w*v+z) :
    w*f a+z*a ≤ w*f b+z*b := by
  obtain ⟨t,at',tb,peak⟩ := peak_on ab (tiltedNear hf hw z)
  rcases tb.eq_or_lt with eq|lt
  · subst t
    exact peak a le_rfl ab
  obtain ⟨v,H,h⟩ := hz t at' lt
  obtain ⟨d,hd,k⟩ := H ((w*v+z)/2) (by linarith)
  let y := min (t+d) b
  have ty : t < y := lt_min (by linarith) lt
  have h1 := k y ty (min_le_left _ _)
  have h2 := peak y (at'.trans ty.le) (min_le_right _ _)
  have h3 := mul_pos h (sub_pos.mpr ty)
  rcases hw with rfl|rfl <;> linarith

lemma fast (sys : SystemAt m l f t) (hl : 0 < l)
    (val : 0 ≤ f t) (go : 1 ≤ t → drift m l < f t - min (f (t-1)) (1-m.p)) :
    ∃ v, Rate f t v ∧ 0 < v := by
  unfold SystemAt at sys
  split at sys
  · split at sys
    · exact ⟨_,sys,add_pos_of_nonneg_of_pos val (mul_pos m.pp hl)⟩
    · obtain ⟨u,_,ut,_,H⟩ := sys
      exact ⟨_,H,div_pos (mul_pos m.pp (by linarith)) (sub_pos.mpr ut)⟩
  · rename_i h
    specialize go (le_of_not_gt h)
    unfold drift at go
    split at sys
    · rename_i ge
      rw [min_eq_right ge.le] at go
      exact ⟨_,sys,by linarith⟩
    · rename_i ge
      rw [min_eq_left (le_of_not_gt ge)] at go
      split at sys
      · exact ⟨_,sys,by linarith⟩
      · obtain ⟨u,_,ut,_,H⟩ := sys
        exact ⟨_,H,div_pos (mul_pos (mul_pos m.pp m.bp) hl) (sub_pos.mpr ut)⟩

lemma slow (sys : SystemAt m l f t) (ht : 1 ≤ t) (gap : f t - f (t-1) ≤ m.p) :
    Rate f t (f t - min (f (t-1)) (1-m.p) - drift m l) := by
  rw [SystemAt,ite_eq_right ht.not_gt] at sys
  split at sys
  · rename_i gt
    rw [min_eq_right gt.le,drift,show f t - (1-m.p) - m.p*(1-m.b*l) =
      f t - 1 + m.b*m.p*l by ring]
    exact sys
  · rename_i le
    rw [min_eq_left (le_of_not_gt le)]
    simpa only [ite_eq_left gap,drift] using sys

end Card
