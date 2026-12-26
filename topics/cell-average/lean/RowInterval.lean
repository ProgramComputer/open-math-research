import RowPoly

/-!
Only elementary real completeness is needed to find a root between
two opposite signs. The divided difference at a fixed point is a
polynomial, so a bound on it gives the local continuity estimate.
-/
noncomputable section
namespace CellAverage

variable {n : ℕ} {f : RowFn}

theorem Row.bound (hf : Row f) : ∃ K : ℝ, 0 < K ∧
    ∀ x : ℝ, |x| ≤ 1 → |rowVal f x| ≤ K := by
  induction hf with
  | zero => exact ⟨1,zero_lt_one,fun _ _ => by simp [rowVal]⟩
  | @step g a i _ ih =>
    obtain ⟨K,hK,h⟩ := ih
    refine ⟨|a| + K,by positivity,fun x hx => ?_⟩
    apply (abs_add_le _ _).trans
    apply add_le_add _ (h x hx)
    rw [abs_mul,abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

theorem RowDegree.local_bound (hf : RowDegree n f) (s : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x| ≤ 1 → |x-s| < δ →
      |rowVal f x - rowVal f s| < ε := by
  obtain ⟨K,hK,h⟩ := (hf.div s).row.bound
  refine ⟨ε / K,div_pos he hK,fun x hx hd => ?_⟩
  rw [← hf.row.evalDiv,abs_mul]
  exact (mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)).trans_lt
    ((lt_div_iff₀ hK).mp hd)

/-- The supremum of the positions with nonpositive value is a zero. -/
theorem RowDegree.crossing (hf : RowDegree n f) {a b : ℝ}
    (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (fa : rowVal f a < 0) (fb : 0 < rowVal f b) :
    ∃ s, |s| < 1 ∧ rowVal f s = 0 := by
  let S : Set ℝ := {x | a ≤ x ∧ x ≤ b ∧ rowVal f x ≤ 0}
  have haS : a ∈ S := ⟨le_rfl,hab.le,fa.le⟩
  have hS : S.Nonempty := ⟨a,haS⟩
  have hbS : BddAbove S := ⟨b,fun _ h => h.2.1⟩
  let s := sSup S
  have sa : a ≤ s := le_csSup hbS haS
  have sb : s ≤ b := csSup_le hS (fun _ h => h.2.1)
  have z : rowVal f s = 0 := by
    apply le_antisymm
    · by_contra! p
      obtain ⟨δ,hd,h⟩ := hf.local_bound s p
      obtain ⟨x,hx,hx'⟩ := exists_lt_of_lt_csSup hS (sub_lt_self s hd)
      have xs : x ≤ s := le_csSup hbS hx
      have u : |x| ≤ 1 := abs_le.mpr ⟨ha.trans hx.1,hx.2.1.trans hb⟩
      have v : |x-s| < δ := by
        rw [abs_of_nonpos (sub_nonpos.mpr xs)]
        linarith only [hx']
      exact (h x u v).not_ge (by linarith only [neg_le_abs (rowVal f x - rowVal f s),hx.2.2])
    · by_contra! p
      obtain ⟨δ,hd,h⟩ := hf.local_bound s (neg_pos.mpr p)
      have lt : s < b := sb.lt_of_ne (fun e => p.not_ge (e.symm ▸ fb.le))
      obtain ⟨x,sx,hx⟩ := exists_between (lt_min lt (lt_add_of_pos_right s hd))
      obtain ⟨xb,xd⟩ := lt_min_iff.mp hx
      have u := abs_le.mpr ⟨ha.trans (sa.trans sx.le),xb.le.trans hb⟩
      have v : |x-s| < δ := by
        rw [abs_of_pos (sub_pos.mpr sx)]
        linarith only [xd]
      apply sx.not_ge
      apply le_csSup hbS
      exact ⟨sa.trans sx.le,xb.le,by linarith only [le_of_abs_le (h x u v).le]⟩
  have sa' : a < s := sa.lt_of_ne (fun e => fa.ne (e.symm ▸ z))
  have sb' : s < b := sb.lt_of_ne (fun e => fb.ne' (e ▸ z))
  exact ⟨s,abs_lt.mpr ⟨ha.trans_lt sa',sb'.trans_le hb⟩,z⟩

theorem RowDegree.opposite (hf : RowDegree n f) {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (fa : rowVal f a < 0) (fb : 0 < rowVal f b) :
    ∃ s, |s| < 1 ∧ rowVal f s = 0 := by
  rcases lt_or_ge a b with hab|hab
  · exact hf.crossing (abs_le.mp ha).1 (abs_le.mp hb).2 hab fa fb
  have lt : b < a := hab.lt_of_ne (by rintro rfl; exact fa.not_ge fb.le)
  have hg : RowDegree n (fun w => (-1)*f w) := hf.rowX.constMul (-1)
  obtain ⟨s,hs,z⟩ := hg.crossing (abs_le.mp hb).1 (abs_le.mp ha).2 lt
    (show (-1) * rowVal f b < 0 by linarith only [fb])
    (show 0 < (-1) * rowVal f a by linarith only [fa])
  exact ⟨s,hs,by simpa [rowVal] using z⟩

end CellAverage
