import PlantFormula

/-! An exact sum of squares certifies the global minimum of (23). -/
namespace Economic
noncomputable section
open Finset

theorem plan_feasible (b : Data) (N : ℕ) : Feasible b N (plan b N) := by
  refine ⟨rfl, fun i _ => ?_⟩
  simp [plan, f, g]

/-- The linear differences weighted by the planned adjoint telescope to the
terminal penalty difference. Every other term is a squared input error. -/
theorem objective_gap (b : Data) (N : ℕ) {p : Plan} (hp : Feasible b N p) :
    objective b N p - objective b N (plan b N) =
      ∑ i ∈ range N, (p.u i - input b N i)^2 := by
  let q := plan b N
  let A := fun i => q.lam i * (p.x i - q.x i)
  have hA : A 0 = 0 := by simp [A, q, plan, hp.1]
  have hB : A N = b.L * (p.x N - q.x N) := by simp [A, q, plan]
  calc
    _ = ∑ i ∈ range N, ((cost (out b (p.x i) (p.u i)) (p.u i)
              - cost (out b (q.x i) (q.u i)) (q.u i)) + (A (i+1) - A i)) := by
      rw [sum_add_distrib, sum_sub_distrib, sum_range_sub A, hA, hB]
      unfold objective
      dsimp only [q]
      ring
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      have hx : p.x (i+1) = p.u i := (hp.2 i h).1
      have hq : q.x (i+1) = q.u i := ((plan_feasible b N).2 i h).1
      have hu : q.u i = input b N i := rfl
      have hl : q.lam i = 1 := ite_eq_right h.ne
      have ht : q.lam (i+1) = if i+1 = N then b.L else 1 := rfl
      dsimp only [A]
      rw [hx, hq, hu, hl, ht]
      unfold cost out model input center
      split <;> ring

theorem solve (b : Data) (N : ℕ) : Optimal b N (plan b N) := by
  refine ⟨plan_feasible b N, fun p hp => ?_⟩
  rw [← sub_nonneg, objective_gap b N hp]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem unique_input (b : Data) (N : ℕ) {p : Plan} (hp : Optimal b N p)
    (i : ℕ) (hi : i < N) : p.u i = input b N i := by
  have he := sub_eq_zero.mpr (le_antisymm (hp.2 _ (plan_feasible b N)) ((solve b N).2 p hp.1))
  rw [objective_gap b N hp.1] at he
  have hsq := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp he i (mem_range.mpr hi)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

end
end Economic
