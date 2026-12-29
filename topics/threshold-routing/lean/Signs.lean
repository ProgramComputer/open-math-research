import RightEdge
import GridPaths

noncomputable section
namespace Routing.System
variable {M : System} {D g : ℝ} {v : Table}

/-- At a local extremum, the departure part on the left forces a
strict residual. This also works on the zero axes. -/
private theorem neighbors {x : Table} {i j a b : ℕ} {R : ℝ → ℝ → Prop}
    (hr : ∀ y, R y y) (hi : i ≤ a) (hj : j ≤ b)
    (h : ∀ k m, k ≤ a → m ≤ b → GridAdj i j k m → R (x k m) (x i j)) :
    R (x (i-1) j) (x i j) ∧ R (x i (j-1)) (x i j) ∧
      (i < a → R (x (i+1) j) (x i j)) ∧ (j < b → R (x i (j+1)) (x i j)) := by
  refine ⟨?_,?_,fun ha => h _ _ ha hj (.inl ⟨rfl,rfl⟩),
    fun hb => h _ _ hi hb (.inr (.inr (.inl ⟨rfl,rfl⟩)))⟩
  · by_cases e : i = 0
    · rw [e]; exact hr _
    exact h _ _ (by omega) hj (.inr (.inl ⟨by omega, rfl⟩))
  by_cases e : j = 0
  · rw [e]; exact hr _
  exact h _ _ hi (by omega) (.inr (.inr (.inr ⟨rfl,by omega⟩)))

theorem can_rise (hD : 0 ≤ D) (e : M.Bellman D g v) (ha : 0 < M.a)
    (i j) (hi : i ≤ M.a) (hj : j ≤ M.b) (p : 0 < M.X D v i j)
    (h : i < M.a ∨ (j < M.b ∧ M.src D v j ≤ 0)) :
    ∃ k m, k ≤ M.a ∧ m ≤ M.b ∧ GridAdj i j k m ∧ M.X D v i j < M.X D v k m := by
  by_contra! hh
  obtain ⟨a,b,c,d⟩ := neighbors (x := M.X D v) (R := (· ≤ ·)) (fun _ => le_rfl) hi hj hh
  have low := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) i)
  have low' := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) j)
  have dp := mul_nonneg hD p.le
  rcases hi.eq_or_lt with f | f
  · subst i
    obtain ⟨k,l⟩ := h.resolve_left (lt_irrefl _)
    have w := mul_le_mul_of_nonneg_left (d k) (add_nonneg M.h0 M.l0)
    have y := Xedge e ha k
    unfold lhs at y
    linarith only [p,dp,low,low',w,l,y]
  have q : M.lowX D v i j ≤ M.X D v i j := by
    unfold lowX
    split
    next k => exact d k
    exact combined_hi (c f)
  have y := Xinterior e f hj
  unfold lhs at y
  linarith only [p,dp,low,low',y,remn_nn hD hj,mul_le_mul_of_nonneg_left (c f) M.h0,
    mul_le_mul_of_nonneg_left q M.l0]

theorem can_fall (hD : 0 ≤ D) (e : M.Bellman D g v) (ha : 0 < M.a)
    (i j) (hi : i ≤ M.a) (hj : j ≤ M.b) (p : M.X D v i j < 0) (jp : 0 < j)
    (h : i < M.a ∨ (j < M.b ∧ 0 ≤ M.src D v j)) :
    ∃ k m, k ≤ M.a ∧ m ≤ M.b ∧ GridAdj i j k m ∧ M.X D v k m < M.X D v i j := by
  by_contra! hh
  obtain ⟨a,b,c,d⟩ := neighbors (x := M.X D v) (R := (· ≥ ·)) (fun _ => le_rfl) hi hj hh
  have low := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) i)
  have low' := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) j)
  have dp := mul_nonpos_of_nonneg_of_nonpos hD p.le
  rcases hi.eq_or_lt with f | f
  · subst i
    obtain ⟨k,l⟩ := h.resolve_left (lt_irrefl _)
    have w := mul_le_mul_of_nonneg_left (d k) (add_nonneg M.h0 M.l0)
    have y := Xedge e ha k
    unfold lhs at y
    linarith only [p,dp,low,low',w,l,y]
  have q : M.X D v i j ≤ M.lowX D v i j := by
    unfold lowX
    split
    next k => exact d k
    exact combined_lo (c f)
  have y := Xinterior e f hj
  unfold lhs at y
  linarith only [p,dp,low,low',y,remn_eq D hj jp,mul_le_mul_of_nonneg_left (c f) M.h0,
    mul_le_mul_of_nonneg_left q M.l0]

end Routing.System
end
