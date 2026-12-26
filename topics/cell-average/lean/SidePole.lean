import SideFraction

/-! For an interior weight the three capacity indices are strictly
below n. Replacing c and d by the common pole 1/M therefore gives
a finite upper bound even though the top kernels have a pole. -/
noncomputable section
namespace CellAverage

private theorem pole_factor {M h A : ℝ}
    (p : h*M < 1) (ha : 0 ≤ A) : M-A ≤ M*(1-h*A) := by
  linarith only [mul_le_mul_of_nonneg_right p.le ha]

theorem side_pole_bound {A B L M c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (pc : c*M < 1) (pd : d*M < 1)
    (pa : 0 < A) (ha : A < M) (pl : 0 ≤ L) (hl : L < B) (hb : B < M) :
    c*d*A*(B-L) / ((1-d*A)*(1-c*B)*(1-c*L)) ≤
      M*A*(B-L) / ((M-A)*(M-B)*(M-L)) := by
  have pm := pa.trans ha
  have pb := pl.trans_lt hl
  have x := sub_pos.mpr ((mul_lt_mul_of_pos_left ha hd).trans pd)
  have y := sub_pos.mpr ((mul_lt_mul_of_pos_left hb hc).trans pc)
  have z := sub_pos.mpr ((mul_lt_mul_of_pos_left (hl.trans hb) hc).trans pc)
  have ax := sub_pos.mpr ha
  have by' := sub_pos.mpr hb
  have lz := sub_pos.mpr (hl.trans hb)
  have gap := sub_pos.mpr hl
  have den := mul_le_mul
    (mul_le_mul (pole_factor pd pa.le) (pole_factor pc pb.le) by'.le (mul_pos pm x).le)
    (pole_factor pc pl) lz.le (mul_pos (mul_pos pm x) (mul_pos pm y)).le
  rw [div_le_div_iff₀ (mul_pos (mul_pos x y) z) (mul_pos (mul_pos ax by') lz)]
  apply le_trans (mul_le_mul_of_nonneg_left den (mul_pos (mul_pos (mul_pos hc hd) pa) gap).le)
  have e : c*M*(d*M) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul pc.le pd.le (mul_pos hd pm).le zero_le_one
  have t := mul_le_mul_of_nonneg_right e
    (mul_pos (mul_pos (mul_pos pm pa) gap) (mul_pos (mul_pos x y) z)).le
  linarith only [t]

theorem side_cap_lt {k n : ℕ} (h : k < n) : capacity k < capacity n := by
  have lt : (k:ℝ) < n := Nat.cast_lt.mpr h
  have le : (0:ℝ) ≤ k := Nat.cast_nonneg k
  unfold capacity
  nlinarith only [lt,le,mul_pos (sub_pos.mpr lt) (add_pos_of_pos_of_nonneg (le.trans_lt lt) le)]

theorem sideWeight_bound {n j : ℕ} {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (pc : c*capacity n < 1) (pd : d*capacity n < 1) (hj : 0 < j) (lt : 2*j < n) :
    sideWeight n c d j ≤
      capacity n * capacity (2*j) * (capacity (n-2*j)-sidePrev n j) /
        ((capacity n-capacity (2*j))*(capacity n-capacity (n-2*j))*(capacity n-sidePrev n j)) := by
  rw [sideWeight_fraction hc pc lt.le d]
  exact side_pole_bound hc hd pc pd (capacity_pos _) (side_cap_lt lt)
    (sidePrev_nonneg n j) (sidePrev_lt lt.le) (side_cap_lt (by omega))

end CellAverage
