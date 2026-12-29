import Differences

noncomputable section
namespace Routing.System
variable {M : System} {D g : ℝ} {v : Table}

/-- Strict excess over the neighbouring values cannot persist. -/
theorem no_max {i j : ℕ} {f : Table} {u w : ℝ} (hD : 0 ≤ D)
    (he : M.lhs D f i j = M.h*u + M.l*w) (pos : 0 < f i j)
    (a : u ≤ f i j) (b : w ≤ f i j)
    (c : f (i-1) j ≤ f i j) (d : f i (j-1) ≤ f i j) : False := by
  unfold lhs at he
  linarith only [pos, he, mul_nonneg hD pos.le,
    mul_le_mul_of_nonneg_left a M.h0, mul_le_mul_of_nonneg_left b M.l0,
    mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) i),
    mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) j)]

theorem no_min {i j : ℕ} {f : Table} {u w : ℝ} (hD : 0 ≤ D)
    (he : M.lhs D f i j = M.h*u + M.l*w) (neg : f i j < 0)
    (a : f i j ≤ u) (b : f i j ≤ w)
    (c : f i j ≤ f (i-1) j) (d : f i j ≤ f i (j-1)) : False := by
  unfold lhs at he
  linarith only [neg, he, mul_nonpos_of_nonneg_of_nonpos hD neg.le,
    mul_le_mul_of_nonneg_left a M.h0, mul_le_mul_of_nonneg_left b M.l0,
    mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) i),
    mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) j)]

theorem B_bound (hD : 0 ≤ D) (e : M.Bellman D g v)
    {x y : ℕ} (hx : x ≤ M.a) (hy : y < M.b) : B v x y ≤ M.r := by
  obtain ⟨i,hi,j,hj,mx⟩ := box_max M.a (M.b-1) (B v)
  have h : j < M.b := by omega
  by_contra! he
  have hgt := he.trans_le (mx x hx y (by omega))
  apply no_max hD (vertical e hi h) ((M.q0.trans_lt M.qr).trans hgt)
  · by_cases a : i < M.a
    · simpa only [B, high, ite_eq_left a, add_sub_add_left_eq_sub] using
        mx (i+1) a j hj
    unfold B high
    rw [ite_eq_right a, ite_eq_right a, ite_eq_left h]
    by_cases b : j+1 < M.b
    · rw [ite_eq_left b, add_sub_add_left_eq_sub]
      exact mx i hi _ (by omega)
    rw [ite_eq_right b, add_sub_cancel_right]
    exact (M.qr.trans hgt).le
  · unfold B forced
    rw [ite_eq_left h]
    by_cases b : j+1 < M.b
    · rw [ite_eq_left b, add_sub_add_left_eq_sub]
      exact mx i hi _ (by omega)
    rw [ite_eq_right b]
    apply le_trans _ hgt.le
    apply sub_le_iff_le_add.mpr
    apply add_le_add_right
    split
    · exact le_max_left _ _
    exact le_rfl
  · exact mx _ ((Nat.sub_le i 1).trans hi) j hj
  · exact mx i hi _ ((Nat.sub_le j 1).trans hj)

theorem G_high (v : Table) {i j : ℕ} (hi : i < M.a) (hj : j < M.b) :
    G (M.high v) i j =
    if i+1 < M.a then G v (i+1) j else M.P-M.q := by
  unfold G high
  rw [ite_eq_left hi]
  split
  · exact add_sub_add_left_eq_sub _ _ _
  ring

theorem G_low (v : Table) {i j : ℕ} (hi : i < M.a) (hj : j < M.b) :
    G (M.forced v) i j =
    if j+1 < M.b then G v i (j+1) else max (A v i (j+1) - M.r) 0 := by
  unfold G forced
  rw [ite_eq_left hj]
  split
  · exact add_sub_add_left_eq_sub _ _ _
  unfold A
  rcases le_total (v i (j+1)) (M.r + v (i+1) (j+1)) with h | h
  · rw [max_eq_right h, sub_self, max_eq_right (by linarith only [h] :
        v i (j+1) - v (i+1) (j+1) - M.r ≤ 0)]
  rw [max_eq_left h, max_eq_left (by linarith only [h] :
      0 ≤ v i (j+1) - v (i+1) (j+1) - M.r)]
  ring

theorem G_nn (hD : 0 ≤ D) (e : M.Bellman D g v)
    {x y : ℕ} (hx : x < M.a) (hy : y < M.b) : 0 ≤ G v x y := by
  obtain ⟨i,hi,j,hj,mx⟩ := box_max (M.a-1) (M.b-1) (fun i j => -G v i j)
  have m (k l) (hk : k < M.a) (hl : l < M.b) : G v i j ≤ G v k l :=
    neg_le_neg_iff.mp (mx k (by omega) l (by omega))
  have a : i < M.a := by omega
  have b : j < M.b := by omega
  by_contra! t
  have hn := (m x y hx hy).trans_lt t
  apply no_min hD (diagonal e a b) hn
  · rw [G_high _ a b]
    split
    next h => exact m _ _ h b
    linarith only [hn, M.rp, M.qr]
  · rw [G_low _ a b]
    split
    next h => exact m _ _ a h
    exact hn.le.trans (le_max_right _ _)
  · exact m _ _ (by omega) b
  · exact m _ _ a (by omega)

theorem G_down (hD : 0 ≤ D) (e : M.Bellman D g v)
    {i j : ℕ} (hi : i < M.a) (hj : j < M.b) :
    max (A v i (j+1) - M.r) 0 ≤ G v i j := by
  apply max_le _ (G_nn hD e hi hj)
  have h := B_bound hD e (x := i+1) hi hj
  unfold G A
  unfold B at h
  linarith only [h]

theorem G_bound (hD : 0 ≤ D) (e : M.Bellman D g v)
    {x y : ℕ} (hx : x < M.a) (hy : y < M.b) : G v x y ≤ M.P - M.q := by
  obtain ⟨i,hi,j,hj,m⟩ := box_max (M.a-1) (M.b-1) (G v)
  have a : i < M.a := by omega
  have b : j < M.b := by omega
  by_contra! t
  have h := t.trans_le (m x (by omega) y (by omega))
  have hn : 0 < G v i j := by linarith only [h, M.rp, M.qr]
  apply no_max hD (diagonal e a b) hn
  · rw [G_high _ a b]
    split
    · exact m _ (by omega) _ hj
    exact h.le
  · rw [G_low _ a b]
    split
    · exact m _ hi _ (by omega)
    exact G_down hD e a b
  · exact m _ (by omega) _ hj
  · exact m _ hi _ (by omega)

end Routing.System
end
