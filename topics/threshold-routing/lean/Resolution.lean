import Existence
import Signs
import PolicyLimit

noncomputable section
namespace Routing
namespace System
variable {M : System} {D g : ℝ} {v : Table}

theorem select (hD : 0 ≤ D) (e : M.Bellman D g v) :
    ∃ t ≤ M.a, ∀ i, i < M.a →
      (i < t → M.X D v i M.b ≤ 0) ∧ (t ≤ i → 0 ≤ M.X D v i M.b) := by
  by_cases h : 0 < M.a
  · have p : 0 ≤ M.X D v M.a M.b := by
      simpa [X] using sub_nonneg.mpr M.rp
    exact grid_cutoff M.a M.b (M.X D v) (M.src D v) p
      (source_order hD e h) (can_rise hD e h) (can_fall hD e h)
  exact ⟨0,Nat.zero_le _,fun i hi => by omega⟩

theorem low_bound (hD : 0 ≤ D) (e : M.Bellman D g v)
    (i j) (h : M.valid i j) (p : Bool) : M.low v p i j ≤ M.forced v i j := by
  by_cases b : j < M.b
  · have y := B_bound hD e h.1 b
    unfold B at y
    cases p <;> simp [low, forced, b]
    linarith only [y]
  by_cases a : i < M.a
  · cases p
    · simpa only [low, forced, Bool.false_eq_true, ite_false, ite_eq_right b, ite_eq_left a]
        using le_max_left (v i j) (M.r + v (i+1) j)
    simpa only [low, forced, ite_true, ite_eq_right b, ite_eq_left a]
      using le_max_right (v i j) (M.r + v (i+1) j)
  simp [low, forced, a, b]

theorem low_select {t} (ht : t ≤ M.a)
    (sel : ∀ i, i < M.a →
      (i < t → M.X D v i M.b ≤ 0) ∧ (t ≤ i → 0 ≤ M.X D v i M.b))
    (i j) (h : M.valid i j) :
    M.low v (M.threshold t 0 i j) i j = M.forced v i j := by
  rcases h.2.eq_or_lt with b | b
  · subst j
    by_cases a : i < M.a
    · obtain ⟨p,q⟩ := sel i a
      simp only [X, ite_eq_left a, T_last, A] at p q
      by_cases u : i < t
      · have win : v i M.b ≤ M.r + v (i+1) M.b := by linarith only [p u]
        simp [low, threshold, forced, a, u, max_eq_right win]
      have lose : M.r + v (i+1) M.b ≤ v i M.b := by linarith only [q (le_of_not_gt u)]
      simp [low, threshold, forced, a, u, max_eq_left lose]
    have u : ¬ i < t := by omega
    simp [low, threshold, forced, a, u]
  simp [low, threshold, forced, b]

end System

theorem resolution : Claim := by
  intro M α h0 h1
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    exact ⟨M.a, le_rfl, M.optimal_zero⟩
  have hD := div_nonneg (mul_nonneg M.pos.le (sub_nonneg.mpr h1)) h.le
  obtain ⟨g,v,eq⟩ := M.solve hD
  obtain ⟨t,ht,sel⟩ := System.select hD eq
  exact ⟨t, ht, System.optimal_of_bellman h h1 eq (System.low_select ht sel) (System.low_bound hD eq)⟩

#print axioms resolution

end Routing
end
