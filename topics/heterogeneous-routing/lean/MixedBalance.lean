import MixedQuestion
import Mathlib.Topology.Order.IntermediateValue

/-!
# Balancing increasing marginal costs

Invert each marginal on the interval from zero to the full demand. Vary a
common price from the smallest initial marginal to the smallest marginal
at full demand. The sum of the resulting flows crosses the target total.
-/

namespace Mixed

open Set

private theorem clipped_inverse (m : ℝ → ℝ) (hc : ContinuousOn m (Ici 0))
    (hi : StrictMonoOn m (Ici 0)) {T : ℝ} (ht : 0 < T) :
    ∃ y : ℝ → ℝ, Continuous y ∧ (∀ p, 0 ≤ y p) ∧
      ∀ p, p ≤ m T → m (y p) = max p (m 0) := by
  have hc' : ContinuousOn m (Icc 0 T) := hc.mono Icc_subset_Ici_self
  have hr : m 0 ≤ m T := (hi (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht).le
  have hex : ∀ p : ℝ, ∃ x : Icc 0 T, m x = min (max p (m 0)) (m T) := by
    intro p
    obtain ⟨x, hx, hmx⟩ := intermediate_value_Icc ht.le hc'
      (show min (max p (m 0)) (m T) ∈ Icc (m 0) (m T) from
        ⟨le_min (le_max_right _ _) hr, min_le_right _ _⟩)
    exact ⟨⟨x, hx⟩, hmx⟩
  choose y hy using hex
  have he : Continuous (fun x : Icc 0 T => m x) :=
    continuousOn_iff_continuous_domRestrict.mp hc'
  have hm : Function.Injective (fun x : Icc 0 T => m x) :=
    fun x x' h => Subtype.ext (hi.injOn x.property.1 x'.property.1 h)
  have cy : Continuous y := by
    apply (he.isClosedEmbedding hm).toIsEmbedding.continuous_iff.mpr
    rw [show (fun x : Icc 0 T => m x) ∘ y = fun p => min (max p (m 0)) (m T)
          from funext hy]
    exact (continuous_id.max continuous_const).min continuous_const
  exact ⟨fun p => (y p).val, continuous_subtypeVal.comp cy, fun p => (y p).property.1,
    fun p hp => (hy p).trans (min_eq_left (max_le hp hr))⟩

/-- The prescribed total can be split so that every used link minimizes
the marginal among all links, including the unused ones. -/
theorem balance {n : ℕ} (hn : 1 ≤ n) (M : Fin n → ℝ → ℝ)
    (hc : ∀ j, ContinuousOn (M j) (Set.Ici 0))
    (hi : ∀ j, StrictMonoOn (M j) (Set.Ici 0)) {T : ℝ} (ht : 0 < T) :
    ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i) = T ∧
      ∀ i j, 0 < y i → M i (y i) ≤ M j (y j) := by
  choose y cy hy hm using fun j => clipped_inverse (M j) (hc j) (hi j) ht
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ (fun i => M i 0) hne
  obtain ⟨b, _, hb⟩ := Finset.exists_min_image Finset.univ (fun i => M i T) hne
  have hab : M a 0 ≤ M b T :=
    (ha b (Finset.mem_univ b)).trans ((hi b) (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht).le
  have hcorr (j : Fin n) (p : ℝ) (hp : p ≤ M b T) :
      M j (y j p) = max p (M j 0) := hm j p (hp.trans (hb j (Finset.mem_univ _)))
  have hzero : (∑ i, y i (M a 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact (hi i).injOn (hy i _) (mem_Ici.mpr le_rfl)
      ((hcorr i _ hab).trans (max_eq_right (ha i (Finset.mem_univ _))))
  have hfull : y b (M b T) = T := by
    apply (hi b).injOn (hy b _) ht.le
    exact (hcorr b _ le_rfl).trans
      (max_eq_left ((hi b) (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht).le)
  have htotal : T ≤ ∑ i, y i (M b T) :=
    hfull.symm.trans_le (Finset.single_le_sum (f := fun i => y i (M b T))
      (fun i _ => hy i _) (Finset.mem_univ b))
  have cs : Continuous (fun p => ∑ i, y i p) :=
    continuous_finsetSum _ (fun i _ => cy i)
  obtain ⟨p, hp, hsum⟩ := intermediate_value_Icc hab cs.continuousOn
    (show T ∈ Icc (∑ i, y i (M a 0)) (∑ i, y i (M b T))
      from ⟨hzero.trans_le ht.le, htotal⟩)
  refine ⟨fun i => y i p, fun i => hy i p, hsum, ?_⟩
  intro i j hi'
  have hm0 : M i 0 < M i (y i p) := hi i (mem_Ici.mpr le_rfl) (hy i p) hi'
  have hl : M i 0 < p := by
    by_contra! he
    exact hm0.ne ((hcorr i p hp.2).trans (max_eq_right he)).symm
  exact ((hcorr i p hp.2).trans (max_eq_left hl.le)).trans_le
    ((le_max_left p (M j 0)).trans_eq (hcorr j p hp.2).symm)

end Mixed
