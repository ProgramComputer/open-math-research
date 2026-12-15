import KtNetwork

/-! Admissibility of the losses and the two-agent mixing matrix. -/
namespace Split

theorem line_valid {a b : ℝ} (h : a^2 + b^2 ≤ 1) (x : V) :
    Valid (line a b) (a,b) x := by
  refine ⟨?_, ?_, ?_⟩
  · intro r _ _ y z
    simp only [line, blend]
    exact le_of_eq (by ring)
  · intro y z
    simp only [line, length, Prod.fst_sub, Prod.snd_sub]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    calc
      _ = (a^2 + b^2) * ((y.1-z.1)^2 + (y.2-z.2)^2)
          - (b*(y.1-z.1) - a*(y.2-z.2))^2 := by ring
      _ ≤ 1 * ((y.1-z.1)^2 + (y.2-z.2)^2) :=
        (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right h (by positivity))
      _ = _ := one_mul _
  · intro y
    simp only [line]
    exact le_of_eq (by ring)

theorem kink_valid {X b y : ℝ} (hb : b^2 = 1) (hy : b*y ≤ 0) :
    Valid (kink X b) (-1,0) (X,y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr hr' u v
    have hs := sub_nonneg.mpr hr'
    simp only [kink, blend]
    apply max_le
    · exact le_trans (le_of_eq (by ring :
          -(r*u.1 + (1-r)*v.1) = r*(-u.1) + (1-r)*(-v.1)))
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hr)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hs))
    · exact le_trans (le_of_eq (by ring :
          -X + b*(r*u.2 + (1-r)*v.2) = r*(-X + b*u.2) + (1-r)*(-X + b*v.2)))
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hr)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hs))
  · intro u v
    simp only [kink, length, Prod.fst_sub, Prod.snd_sub]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      linarith only [sq_nonneg (u.2-v.2)]
    · apply Real.le_sqrt_of_sq_le
      rw [sq_abs, show -X + b*u.2 - (-X + b*v.2) = b*(u.2-v.2) by ring,
        mul_pow, hb, one_mul]
      exact le_add_of_nonneg_left (sq_nonneg _)
  · intro u
    simp only [kink]
    rw [max_eq_left (show -X + b*y ≤ -X by linarith)]
    exact le_trans (le_of_eq (by ring : -X + -1*(u.1-X) + 0*(u.2-y) = -u.1))
      (le_max_left _ _)

theorem cost_kink {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    cost (kink X (-1), kink X 1) (symm X Y) = -X + Y/2 := by
  simp only [cost, kink, symm, Prod.fst_zero, Prod.snd_zero, neg_one_mul, one_mul,
    neg_neg, neg_zero, add_zero]
  rw [max_eq_left (show -X + -Y ≤ -X by linarith),
    max_eq_right (show -X ≤ -X + Y by linarith), max_eq_left (neg_nonpos.mpr hx)]
  ring

theorem mix_symm (i : ℕ) (x y : ℝ) :
    gossip i (symm x y) = symm x ((1/2 : ℝ)^i * y) := by
  induction i with
  | zero => simp [gossip]
  | succ i ih =>
    rw [gossip, ih, pow_succ]
    simp only [mix, symm, blend, Prod.mk.injEq]
    exact ⟨⟨by ring, by ring⟩, by ring, by ring⟩

/-- The entries are listed in row order. Positive off-diagonal entries connect
the two vertices. The final two clauses express the squared norm bound for
the centered matrix and its attainment at (1,-1). -/
def MatrixOK : Prop :=
  ∃ a b c d : ℝ,
    a = 3/4 ∧ b = 1/4 ∧ c = 1/4 ∧ d = 3/4 ∧
    b = c ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    a+b = 1 ∧ c+d = 1 ∧ a+c = 1 ∧ b+d = 1 ∧
    (∀ z : Pair, mix z =
      ((a*z.1.1 + b*z.2.1, a*z.1.2 + b*z.2.2),
       (c*z.1.1 + d*z.2.1, c*z.1.2 + d*z.2.2))) ∧
    (∀ u v : ℝ, (a*u + b*v - (u+v)/2)^2 + (c*u + d*v - (u+v)/2)^2 ≤ (u^2 + v^2)/4) ∧
    (a-b)^2 + (c-d)^2 = (1^2 + (-1)^2)/4

theorem matrix_ok : MatrixOK := by
  refine ⟨3/4, 1/4, 1/4, 3/4, rfl, rfl, rfl, rfl, rfl, by positivity, by positivity,
    by positivity, by positivity, by ring, by ring, by ring, by ring, ?_, ?_, by ring⟩
  · intro z
    simp only [mix, blend, Prod.mk.injEq]
    exact ⟨⟨by ring, by ring⟩, by ring, by ring⟩
  · intro u v
    linarith only [sq_nonneg (u+v)]

end Split
