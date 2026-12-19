import ExactBase

noncomputable section
namespace ExactGauge.Angle

variable {N : ℕ}

/-- A finite collection from a grid of spacing 1/c in an interval of length D. -/
lemma gridCount (s : Finset (Fin N)) {c D : ℝ} (hc : 0 < c) (hd : 0 ≤ D)
    (hs : ∀ i ∈ s, ∀ k ∈ s, |(i.val : ℝ)/c - (k.val : ℝ)/c| ≤ D) :
    (s.card : ℝ) ≤ D * c + 1 := by
  rcases s.eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty, Nat.cast_zero]
    positivity
  let a := s.min' h
  let b := s.max' h
  have ha : a ∈ s := s.min'_mem h
  have hb : b ∈ s := s.max'_mem h
  have hab : a.val ≤ b.val := s.min'_le b hb
  have hcard : s.card ≤ (Finset.Icc a.val b.val).card := by
    apply Finset.card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro i hi
    exact Finset.mem_Icc.mpr ⟨s.min'_le i hi, s.le_max' i hi⟩
  rw [Nat.card_Icc] at hcard
  have hcast := (Nat.cast_le (α := ℝ)).mpr hcard
  rw [Nat.cast_sub (hab.trans (Nat.le_succ _)), Nat.cast_succ] at hcast
  have hdiff := (abs_le.mp (hs b hb a ha)).2
  rw [div_sub_div_same] at hdiff
  linarith only [hcast, (div_le_iff₀ hc).mp hdiff]

lemma floorDist {T x y : ℝ} (hT : 0 < T) (h : ⌊T*x⌋ = ⌊T*y⌋) :
    |x-y| ≤ 1/T := by
  have hx := Int.floor_le (T*x)
  have hx' := Int.lt_floor_add_one (T*x)
  rw [h] at hx hx'
  apply (le_div_iff₀ hT).mpr
  rw [← abs_of_pos hT, ← abs_mul]
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (T*y)], by linarith [Int.floor_le (T*y)]⟩

lemma pixelDist {T : ℝ} {u v : Pt} (hT : 0 < T) (h : pixel T u = pixel T v) :
    Near u v (1/T) :=
  ⟨floorDist hT (congrArg Prod.fst h), floorDist hT (congrArg Prod.snd h)⟩

def slope (j : Fin N) : ℝ := (j.val : ℝ)/N

lemma slopeUnit (hN : 0 < (N : ℝ)) (j : Fin N) : |slope j| ≤ 1 := by
  unfold slope
  rw [abs_of_nonneg (by positivity), div_le_iff₀ hN, one_mul]
  exact_mod_cast j.isLt.le

lemma residual {T : ℝ} {u v : Pt} (hT : 0 < T) (h : pixel T u = pixel T v)
    {s : ℝ} (hs : |s| ≤ 1) :
    |(u.2 - s*u.1) - (v.2 - s*v.1)| ≤ 2/T := by
  obtain ⟨hx, hy⟩ := pixelDist hT h
  rw [show u.2 - s*u.1 - (v.2 - s*v.1) = u.2-v.2-s*(u.1-v.1) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hm := mul_le_mul_of_nonneg_right hs (abs_nonneg (u.1-v.1))
  rw [show 2/T = 1/T + 1/T by ring]
  linarith

lemma parallelDist {T : ℝ} {p : Samples N → Pt} (hN : 0 < (N : ℝ)) (hT : 0 < T)
    (hp : Racing N p) {j l i k i' k' : Fin N}
    (h : pixel T (p (j,i)) = pixel T (p (l,k)))
    (h' : pixel T (p (j,i')) = pixel T (p (l,k'))) :
    |slope j - slope l| * |(i.val : ℝ)/(2*N) - (i'.val : ℝ)/(2*N)| ≤ 4/T := by
  obtain ⟨a,b,he⟩ := hp j
  obtain ⟨a',b',he'⟩ := hp l
  have hu := residual hT h (slopeUnit hN l)
  have hv := residual hT h' (slopeUnit hN l)
  let f (x y : Pt) := x.2 - slope l * x.1 - (y.2 - slope l * y.1)
  let u := f (p (j,i)) (p (l,k))
  let v := f (p (j,i')) (p (l,k'))
  have hdiff : u - v = (slope j - slope l) *
      ((i.val : ℝ)/(2*N) - (i'.val : ℝ)/(2*N)) := by
    dsimp [u, v, f, slope]
    rw [(he i).2, (he i').2, (he' k).2, (he' k').2, (he i).1, (he i').1]
    ring
  rw [← abs_mul, ← hdiff]
  exact (abs_sub u v).trans ((add_le_add hu hv).trans (by apply le_of_eq; ring))

end ExactGauge.Angle
