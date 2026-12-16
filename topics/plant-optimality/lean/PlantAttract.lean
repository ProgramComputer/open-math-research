import PlantQuestion
import PlantSolve

/-! Local attraction of the input estimate and modifier without imposing
the initialization in Algorithm 2. -/
namespace Economic
noncomputable section

private theorem local_gradient (P : ℝ → ℝ) (hd : deriv P 1 = 1)
    (h2 : HasDerivAt (deriv P) 0 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : ℝ, |v-1| ≤ ε → |deriv P v - 1| ≤ (1/2) * |v-1| := by
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (h2.isLittleO.def (show (0 : ℝ) < 1/2 by norm_num))
  refine ⟨ε, hε, fun v hv => ?_⟩
  have hv' : v ∈ Metric.closedBall (1 : ℝ) ε := by
    rwa [Metric.mem_closedBall, Real.dist_eq]
  simpa [hd, Real.norm_eq_abs] using hb hv'

private theorem controller_step {P : ℝ → ℝ} {σ : ℝ} {n : ℕ} (hn : 2 ≤ n)
    {r s : Frame} (h : Update P σ (2*n) r s) :
    s.b.v - 1 = -(r.b.m/2) ∧
      s.b.m = (1-σ)*r.b.m + σ*(deriv P r.b.v - 1) := by
  obtain ⟨_, _, _, ho, _, _, _, _, hv, _, hg, hm⟩ := h
  constructor
  · rw [hv, unique_input r.b (2*n) ho _ (by omega)]
    unfold input center
    rw [ite_eq_right (by omega)]
    ring
  · have hH : HasDerivAt (H r.b.d) 1 r.b.v :=
      (hasDerivAt_id' r.b.v).add_const r.b.d
    rw [hm, hg.deriv, hH.deriv]

/-- The modifier and input estimate contract geometrically near (0,1).
The neighborhood and rate work uniformly over all even horizons at least four. -/
theorem attract (P : ℝ → ℝ) (hd : deriv P 1 = 1) (h2 : HasDerivAt (deriv P) 0 1)
    (σ : ℝ) (hs : 0 < σ) (ht : σ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 2 ≤ n → ∀ r : ℕ → Frame,
      (∀ k, Update P σ (2*n) (r k) (r (k+1))) →
      |(r 0).b.v-1| ≤ ε → |(r 0).b.m| ≤ ε →
      ∀ k : ℕ, |(r k).b.v-1| ≤ (1-σ/2)^k * ε ∧ |(r k).b.m| ≤ (1-σ/2)^k * ε := by
  obtain ⟨ε, hε, hb⟩ := local_gradient P hd h2
  have hq : 0 ≤ 1 - σ/2 := by linarith
  have hq' : 1 - σ/2 ≤ 1 := by linarith
  refine ⟨ε, hε, ?_⟩
  intro n hn r hrun hv hm k
  induction k with
  | zero => simpa using And.intro hv hm
  | succ k ih =>
    obtain ⟨hu, hg⟩ := controller_step hn (hrun k)
    let R := (1-σ/2)^k * ε
    have hR : R ≤ ε := mul_le_of_le_one_left hε.le (pow_le_one₀ hq hq')
    have hR0 : 0 ≤ R := (abs_nonneg _).trans ih.2
    have hdR : |deriv P (r k).b.v - 1| ≤ (1/2)*R :=
      (hb _ (ih.1.trans hR)).trans (mul_le_mul_of_nonneg_left ih.1 (by norm_num))
    rw [pow_succ', mul_assoc, hu, hg]
    constructor
    · rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        _ ≤ (1/2) * R := by linarith only [show |(r k).b.m| ≤ R from ih.2]
        _ ≤ (1-σ/2) * R := mul_le_mul_of_nonneg_right (by linarith) hR0
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht), abs_of_pos hs]
      calc
        _ ≤ (1-σ)*R + σ*((1/2)*R) := add_le_add
          (mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr ht))
          (mul_le_mul_of_nonneg_left hdR hs.le)
        _ = (1-σ/2)*R := by ring

end
end Economic
