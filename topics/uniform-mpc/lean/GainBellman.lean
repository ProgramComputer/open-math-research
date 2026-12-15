import GainControl

/-! Existence and the dynamic programming identities for the finite-horizon
cost. Compactness is only required of the set of admissible controls. -/
namespace Gain

variable {X U : Type} (f : X → U → X) (stage : X → U → ℝ)

structure Bellman : Prop where
  exists_min : ∀ n x, ∃ u, minimizes f stage n x u
  nonneg : (∀ x u, 0 ≤ stage x u) → ∀ n x, 0 ≤ value f stage n x
  zero : ∀ x, value f stage 0 x = 0
  test : ∀ n x u, value f stage (n+1) x ≤ stage x u + value f stage n (f x u)
  eq_opt : ∀ n x u, minimizes f stage (n+1) x u →
    value f stage (n+1) x = stage x (u 0) + value f stage n (f x (u 0))

variable [MetricSpace X] [MetricSpace U]
  (hf : Continuous (Function.uncurry f)) (hs : Continuous (Function.uncurry stage))

include hf hs in
private theorem continuous_cost (n : ℕ) :
    Continuous (fun p : X × (ℕ → U) => cost f stage n p.1 p.2) := by
  induction n with
  | zero => simpa only [cost] using (continuous_const (X := X × (ℕ → U)) (y := (0 : ℝ)))
  | succ n ih =>
    have head : Continuous (fun p : X × (ℕ → U) => (p.1, p.2 0)) :=
      continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)
    have tail : Continuous (fun p : X × (ℕ → U) => fun k => p.2 (k+1)) :=
      continuous_pi (fun k => (continuous_apply (k+1)).comp continuous_snd)
    simp only [cost]
    exact (hs.comp head).add (ih.comp ((hf.comp head).prodMk tail))

variable [CompactSpace U] [Nonempty U]

include hf hs in
theorem bellman : Bellman f stage := by
  have exists_min (n : ℕ) (x : X) : ∃ u, minimizes f stage n x u := by
    have hc : Continuous (cost f stage n x) :=
      (continuous_cost f stage hf hs n).comp (continuous_const.prodMk continuous_id)
    obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
    exact ⟨u, isMinOn_univ_iff.mp hu⟩
  have attained {n : ℕ} {x : X} {u : ℕ → U} (hu : minimizes f stage n x u) :
      value f stage n x = cost f stage n x u := by
    unfold value
    exact ciInf_eq_of_forall_ge_of_forall_gt_exists_lt hu (fun _ h => ⟨u, h⟩)
  have test (n : ℕ) (x : X) (u : U) :
      value f stage (n+1) x ≤ stage x u + value f stage n (f x u) := by
    obtain ⟨v, hv⟩ := exists_min n (f x u)
    obtain ⟨w, hw⟩ := exists_min (n+1) x
    rw [attained hw, attained hv]
    exact hw (fun k => Nat.casesOn (motive := fun _ => U) k u v)
  refine ⟨exists_min, ?_, ?_, test, ?_⟩
  · intro h n x
    apply le_ciInf
    intro u
    induction n generalizing x u with
    | zero => simp [cost]
    | succ n ih =>
      rw [cost]
      exact add_nonneg (h _ _) (ih _ _)
  · intro x
    obtain ⟨u, hu⟩ := exists_min 0 x
    rw [attained hu, cost]
  · intro n x u hu
    refine le_antisymm (test n x (u 0)) ?_
    obtain ⟨v, hv⟩ := exists_min n (f x (u 0))
    rw [attained hu, cost, attained hv]
    exact add_le_add_right (hv (fun k => u (k+1))) _

#print axioms bellman

end Gain
