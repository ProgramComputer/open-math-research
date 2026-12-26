import GTarget
import GMargins
import GLower

/-!
The endpoint need not attain its worst value. A single trajectory above the
certificate threshold lets us discard every lower value in taking the supremum.
-/
noncomputable section
namespace Average
variable {σ : Fin 4 → ℝ}

private lemma comparison (hs : Simplex σ) {a : ℝ}
    (ha : a ∈ Gaps 1 1 steps (Last 3)) (h : 2 * demonstrated ≤ a) :
    a + 80 * (1 - σ 3) / 20093741 ≤ Score 1 1 steps σ := by
  obtain ⟨d,hd,f,G,o,x,hf,ho,ini,run,rfl⟩ := ha
  have b := le_csSup (bounded hs) (show
      2 * (f (Output σ x) - f o) / (1 * 1 ^ 2) ∈ Gaps 1 1 steps σ from
    ⟨d,hd,f,G,o,x,hf,ho,ini,run,rfl⟩)
  rw [last_value] at h ⊢
  apply le_trans _ b
  have q := gain hs hf ho ini run (by linarith only [h])
  linarith only [q]

/-- The score uses twice the unnormalized gap. -/
theorem separation (hs : Simplex σ) :
    Score 1 1 steps (Last 3) + 80 * (1 - σ 3) / 20093741 ≤ Score 1 1 steps σ := by
  apply (le_sub_iff_add_le).mp
  refine csSup_le ⟨_, feasible⟩ ?_
  intro a ha
  apply (le_sub_iff_add_le).mpr
  rcases le_total (2 * demonstrated) a with h|h
  · exact comparison hs ha h
  · exact le_trans (add_le_add_left h _) (comparison hs feasible le_rfl)

theorem endpoint_optimal : BestScore 1 1 steps = Score 1 1 steps (Last 3) := by
  let S := {a | ∃ σ, Simplex σ ∧ a = Score 1 1 steps σ}
  have hlast : Score 1 1 steps (Last 3) ∈ S := ⟨_, last_valid, rfl⟩
  have hb : ∀ y ∈ S, Score 1 1 steps (Last 3) ≤ y := by
    rintro _ ⟨w,hw,rfl⟩
    have hgain : 0 ≤ 80 * (1-w 3)/20093741 :=
      div_nonneg (by linarith only [mass hw,hw.1 0,hw.1 1,hw.1 2]) (by norm_num)
    exact le_trans (le_add_of_nonneg_right hgain) (separation hw)
  exact le_antisymm (csInf_le ⟨_,hb⟩ hlast) (le_csInf ⟨_,hlast⟩ hb)

theorem exceeds : Score 1 1 steps (Last 3) > Benchmark steps := by
  apply lt_of_lt_of_le _ (le_csSup (bounded last_valid) feasible)
  unfold Benchmark
  rw [sum3]
  norm_num [steps, demonstrated]

theorem resolution : Disproof := by
  intro h
  have bad := (h 3 (by decide) 1 1 (by norm_num) (by norm_num) steps positive).mpr exceeds
  exact (not_lt_of_ge endpoint_optimal.ge) bad

#print axioms Average.resolution
end Average
