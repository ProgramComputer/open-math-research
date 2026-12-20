import PowerLists
import PowerRatio
import PowerSecant

/-! A convex combination switches between two actual permutations.
Its contribution on the entire intervening list is at most the old cost. -/

noncomputable section
namespace PowerOrder

private lemma middle {p a b c y : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hb : 0 < b) (hab : b < a) (hc : c = coeff p a b y)
    (t : ℝ) (ht : 0 ≤ t) (B : List Job) (hy : t + span B ≤ y) :
    c * cost p t B + (1-c) * cost p (t+a) B ≤ cost p (t+b) B := by
  induction B generalizing t with
  | nil => simp [cost]
  | cons k B ih =>
    rw [span_cons, ← add_assoc] at hy
    have ht' := add_pos_of_nonneg_of_pos ht k.pos
    have hr := coeff_mono (y := y) hp hp1 hb hab ht' (by linarith only [hy, span_nonneg B])
    rw [← hc, coeff, div_le_iff₀ (delta_pos hp ht'.le (hb.trans hab)), delta] at hr
    simp only [cost, show t+a+k.time = t+k.time+a by ring,
      show t+b+k.time = t+k.time+b by ring]
    linarith only [mul_le_mul_of_nonneg_left hr k.nonneg, ih _ ht'.le hy]

private lemma ends {u v A D E R T c : ℝ} (hu : 0 ≤ u)
    (hE : D < E) (hT : D < T) (hl : v * (E-D) < u * (E-A))
    (hs : c * (R-A) * (E-D) ≤ (A-D) * (T-E)) :
    u * A + u * c * (R-A) + v * T < v * D + u * T := by
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hE.le)
  linarith only [mul_le_mul_of_nonneg_left hs hu,
    mul_lt_mul_of_pos_right hl (sub_pos.mpr hT)]

/-- In the outstanding concave regime even the comparison at this particular
start time suffices. -/
theorem concave_step {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (i j : Job)
    (hab : j.time < i.time) (t : ℝ) (ht : 0 ≤ t) (B : List Job)
    (hl : cost p t [i,j] < cost p t [j,i]) : Improve p t i j B := by
  rcases eq_or_ne B [] with rfl | hne
  · exact ⟨[i,j], List.Perm.swap j i [], hl⟩
  let y := t+span B
  have hy : t < y := by
    apply lt_add_of_pos_right
    cases B with
    | nil => contradiction
    | cons k L => rw [span_cons]; exact add_pos_of_pos_of_nonneg k.pos (span_nonneg L)
  let c := coeff p i.time j.time y
  have hy0 := ht.trans hy.le
  have ha := i.pos
  have hb := j.pos
  have h₁ := Real.rpow_lt_rpow (add_nonneg hy0 hb.le) (add_lt_add_right hab y) hp
  have h₂ := Real.rpow_lt_rpow hy0 (lt_add_of_pos_right y hb) hp
  have hc : 0 ≤ c := (div_pos (sub_pos.mpr h₁) (delta_pos hp hy0 ha)).le
  have hc' : c ≤ 1 := by
    apply (div_le_one (delta_pos hp hy0 ha)).mpr
    unfold delta
    linarith only [h₂]
  have hmid := middle hp hp1 hb hab (show c = coeff p i.time j.time y by rfl)
    t ht B le_rfl
  have hsec := three_secants hp hp1 hb hab ht hy
  have hd := add_nonneg ht hb.le
  have he := Real.rpow_lt_rpow hd (show t+j.time < t+i.time+j.time by linarith) hp
  have hT := Real.rpow_lt_rpow hd (show t+j.time < y+i.time+j.time by linarith) hp
  have he' := ends (v := j.weight) (c := c) i.nonneg he hT (by
    simp only [cost, show t+j.time+i.time = t+i.time+j.time by ring] at hl
    linarith only [hl]) hsec
  have hmix : c * cost p t (B ++ [i,j]) + (1-c) * cost p t (i :: (B ++ [j])) <
      cost p t (j :: (B ++ [i])) := by
    rw [cost_join, cost, cost, cost, swap_cost, old_cost]
    change i.weight * _ + i.weight * c * _ + _ < _ at he'
    dsimp only [y] at he'
    linarith only [he', hmid]
  by_cases h : cost p t (B ++ [i,j]) < cost p t (j :: (B ++ [i]))
  · exact ⟨_, perm_back i j B, h⟩
  refine ⟨_, perm_swap i j B, ?_⟩
  by_contra! hs
  linarith only [hmix, mul_le_mul_of_nonneg_left (le_of_not_gt h) hc,
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hc')]

end PowerOrder
