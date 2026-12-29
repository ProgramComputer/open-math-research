import Barrier

noncomputable section
namespace Routing.System
variable (M : System)

/-- A lower solution with zero at the empty state. -/
def lower (D g : ℝ) (v : Table) : Prop :=
  v 0 0 = 0 ∧ ∀ i j, M.valid i j → 0 < i+j → g ≤ M.drift D v i j

theorem barriers (D g : ℝ) (hD : 0 ≤ D) :
    (∃ v, M.lower D g v) ∧
      ∃ w : Table, w 0 0 = (0:ℝ) ∧ ∀ i j, M.valid i j → 0 < i+j → M.drift D w i j < g := by
  let z : Table := fun _ _ => 0
  obtain ⟨B,hB,h⟩ := M.bounded (M.drift D z)
  let c := (B + |g| + 1)/M.gap
  have hc : 0 ≤ c := div_nonneg (by linarith only [hB, abs_nonneg g]) M.gap_pos.le
  have ec : c * M.gap = B + |g| + 1 := div_mul_cancel₀ _ M.gap_pos.ne'
  constructor
  · refine ⟨M.tilt z (-c), M.tilt_empty z _, ?_⟩
    intro i j h' hn
    have e : z = M.tilt (M.tilt z (-c)) c := by
      funext x y
      simp [tilt]
    linarith only [wall_shift hD hc e h' hn, ec, (h i j h').1, le_abs_self g]
  refine ⟨M.tilt z c, M.tilt_empty z _, ?_⟩
  intro i j h' hn
  linarith only [wall_shift hD hc (w := z) rfl h' hn, ec, (h i j h').2, neg_le_abs g]

variable {M} {D g : ℝ}

/-- The supremum is taken pointwise. Monotonicity of the right hand side
makes it unnecessary to assume the supremum is attained in advance. -/
theorem envelope (M : System) (hD : 0 ≤ D) (g : ℝ) :
    ∃ u, M.lower D g u ∧ ∀ v, M.lower D g v → ∀ i j, M.valid i j → v i j ≤ u i j := by
  obtain ⟨⟨z,hz⟩,w,hw,hup⟩ := M.barriers D g hD
  have bound (v : Table) (hv : M.lower D g v) : ∀ i j, M.valid i j → v i j ≤ w i j := by
    obtain ⟨x,y,hxy,mx⟩ := M.largest (fun i j => v i j - w i j)
    intro i j h
    by_contra! he
    have hn : 0 < v x y - w x y := lt_of_lt_of_le (sub_pos.mpr he) (mx i j h)
    have pos : 0 < x+y := by
      by_contra! e
      rw [show x = 0 by omega, show y = 0 by omega, hv.1, hw, sub_self] at hn
      exact lt_irrefl _ hn
    exact (hup x y hxy pos).not_ge
      ((hv.2 x y hxy pos).trans (compare_at hD hxy hn.le mx))
  let S := fun (i j : ℕ) => {r | ∃ v, M.lower D g v ∧ v i j = r}
  have ne (i j : ℕ) : (S i j).Nonempty := ⟨_,z,hz,rfl⟩
  let u : Table := fun i j => sSup (S i j)
  have lub (v : Table) (hv : M.lower D g v) (i j) (h : M.valid i j) : v i j ≤ u i j := by
    apply le_csSup (s := S i j) _ ⟨v,hv,rfl⟩
    refine ⟨w i j, ?_⟩
    rintro _ ⟨v',hv',rfl⟩
    exact bound v' hv' i j h
  refine ⟨u, ⟨?_, ?_⟩, lub⟩
  · apply le_antisymm
    · apply csSup_le (ne 0 0)
      rintro _ ⟨v,hv,rfl⟩
      exact hv.1.le
    rw [← hz.1]
    exact lub z hz _ _ ⟨Nat.zero_le _, Nat.zero_le _⟩
  intro i j h hn
  have ep : 0 < M.coeff D i j := by
    have he : (0:ℝ) < i + (j:ℝ) := by exact_mod_cast hn
    unfold coeff
    linarith only [he, hD, M.h0, M.l0]
  unfold drift
  rw [le_sub_comm, mul_comm, ← le_div_iff₀ ep]
  apply csSup_le (ne i j)
  rintro _ ⟨v,hv,rfl⟩
  rw [le_div_iff₀ ep]
  have hvd := hv.2 i j h hn
  unfold drift at hvd
  linarith only [hvd, rhs_mono h (lub v hv)]

/-- Improving all nonempty coordinates preserves the lower inequalities.
The envelope therefore solves every nonempty equation. -/
theorem dirichlet (M : System) (hD : 0 ≤ D) (g : ℝ) :
    ∃ u : Table, u 0 0 = 0 ∧
      ∀ i j, M.valid i j → 0 < i+j → M.drift D u i j = g := by
  obtain ⟨u,hu,lub⟩ := M.envelope hD g
  let w : Table := fun i j =>
    if 0 < i+j then (M.rhs u i j - g) / M.coeff D i j else u i j
  have improve (i j) (h : M.valid i j) (hn : 0 < i+j) :
      M.coeff D i j * w i j = M.rhs u i j - g ∧ u i j ≤ w i j := by
    have ep : 0 < M.coeff D i j := by
      have he : (0:ℝ) < i + (j:ℝ) := by exact_mod_cast hn
      unfold coeff
      linarith only [hD, he, M.h0, M.l0]
    dsimp only [w]
    rw [ite_eq_left hn, mul_div_cancel₀ _ ep.ne', le_div_iff₀ ep]
    have hvd := hu.2 i j h hn
    unfold drift at hvd
    exact ⟨rfl, by linarith only [hvd]⟩
  have mono (i j) (h : M.valid i j) : u i j ≤ w i j := by
    by_cases e : 0 < i+j
    · exact (improve i j h e).2
    simp only [w, ite_eq_right e, le_refl]
  have hw : M.lower D g w := by
    refine ⟨by simp [w, hu.1], ?_⟩
    intro i j h hn
    unfold drift
    rw [(improve i j h hn).1]
    linarith only [rhs_mono h mono]
  refine ⟨u, hu.1, ?_⟩
  intro i j h hn
  have e := (improve i j h hn).1
  rw [le_antisymm (lub w hw i j h) (mono i j h)] at e
  unfold drift
  linarith only [e]

end Routing.System
end
