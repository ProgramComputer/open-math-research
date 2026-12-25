import KTail
import KLift
import KSep

open Polynomial Filter
open scoped Topology
noncomputable section
namespace Threshold

/-- A uniform tail works even for a varying perturbation and a varying radius. -/
private theorem stable_tail {r : ℝ} (hr : 0 < r) (s p : ℕ)
    (q f : ℝ[X]) (hq : q.natDegree = p) (hl : 0 < q.leadingCoeff) (hf : f.natDegree ≤ p) :
    ∃ N : ℕ, ∀ᶠ a : ℝ × ℝ in (𝓝 (0 : ℝ)) ×ˢ (𝓝 r),
      ∀ i : ℕ, N ≤ i → ∀ j : ℕ, j ≤ s → 0 < cell a.2 i j q + a.1 * cell a.2 i j f := by
  let L := (𝓝 (0 : ℝ)) ×ˢ (𝓝 r)
  let U := L ×ˢ (atTop : Filter ℕ)
  have hε : Tendsto (fun z : (ℝ × ℝ) × ℕ => z.1.1) U (𝓝 0) :=
    tendsto_fst.comp tendsto_fst
  have ht : Tendsto (fun z : (ℝ × ℝ) × ℕ => z.1.2) U (𝓝 r) :=
    tendsto_snd.comp tendsto_fst
  have hi : Tendsto (fun z : (ℝ × ℝ) × ℕ => z.2) U atTop := tendsto_snd
  have good : ∀ᶠ z in U, ∀ j ∈ Set.Iic s,
      0 < cell z.1.2 z.2 j q + z.1.1 * cell z.1.2 z.2 j f := by
    apply (eventually_all_finite (Set.finite_Iic s)).2
    intro j _
    have h := (scaled_lim hr ht hi j p q hq.le).add (hε.mul (scaled_lim hr ht hi j p f hf))
    rw [zero_mul, add_zero] at h
    have hpos : 0 < q.coeff p := hq ▸ hl
    filter_upwards [h.eventually_const_lt hpos] with z hz
    rw [← mul_div_assoc, ← add_div] at hz
    exact lt_of_not_ge fun hn => (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn
      (pow_nonneg (Nat.cast_nonneg _) _))) hz
  obtain ⟨a,ha,b,hb,hab⟩ := eventually_prod_iff.mp good
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  exact ⟨N, ha.mono fun _ hx i hi => hab hx (hN i hi)⟩

private theorem finite_open {r : ℝ} (hr : 0 < r) (s N K : ℕ)
    (q f : ℝ[X]) (h : ∀ i : ℕ, K ≤ i → ∀ j : ℕ, j ≤ s → 0 < cell r i j q) :
    ∀ᶠ a : ℝ × ℝ in (𝓝 (0 : ℝ)) ×ˢ (𝓝 r),
      ∀ i ∈ Set.Icc K N, ∀ j ∈ Set.Iic s, 0 < cell a.2 i j q + a.1 * cell a.2 i j f := by
  apply (eventually_all_finite (Set.finite_Icc K N)).2
  intro i hi
  apply (eventually_all_finite (Set.finite_Iic s)).2
  intro j hj
  have ht : Tendsto Prod.snd ((𝓝 (0 : ℝ)) ×ˢ (𝓝 r)) (𝓝 r) := tendsto_snd
  have lim := (cell_lim hr ht i j q).add (tendsto_fst.mul (cell_lim hr ht i j f))
  rw [zero_mul, add_zero] at lim
  exact lim.eventually_const_lt (h i hi.1 j hj)

/-- A finite separator need only correct the initial lags. Full degree
prevents its small multiple from spoiling any of the remaining cells. -/
theorem improve {s p : ℕ} {r : ℝ} (hr : 0 < r) (q : ℝ[X]) (hw : Weak s r q)
    (hl : 0 < q.leadingCoeff) (hd : q.natDegree = p)
    (h : ∀ k, ¬ Feasible s k p r) :
    ∃ g : ℝ[X], g.natDegree ≤ p ∧ g.eval 0 = 0 ∧
      ∀ᶠ t in 𝓝 r, ∀ i : ℕ, 1 ≤ i → ∀ j : ℕ, j ≤ s → 0 < cell t i j g := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (cells_eventually_pos s r hl)
  obtain ⟨f,hf,hz,hstrict⟩ := strict_separator (le_max_left 1 K) (h (max 1 K))
  obtain ⟨N, tail⟩ := stable_tail hr s p q f hd hl hf
  have both := tail.and (finite_open hr s N K q f hK)
  obtain ⟨a, ha, b, hb, hab⟩ := eventually_prod_iff.mp both
  obtain ⟨l,u,⟨hl0,h0u⟩,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp ha
  obtain ⟨ε, he, heu⟩ := exists_between h0u
  have haε : a ε := hlu ⟨hl0.trans he, heu⟩
  let g := q + ε • f
  have dg : g.natDegree ≤ p :=
    (natDegree_add_le _ _).trans (max_le hd.le (natDegree_smul_le _ _ |>.trans hf))
  have eg (t : ℝ) (i j : ℕ) : cell t i j g = cell t i j q + ε * cell t i j f := by
    rw [show g = q + ε • f from rfl, cell_add, cell_smul]
  refine ⟨g,dg,?_,?_⟩
  · simpa only [cell_zero_stage, Nat.cast_zero, hw.1, hz, mul_zero, add_zero] using eg r 0 0
  have pre : ∀ᶠ t in 𝓝 r, ∀ i ∈ Set.Icc 1 K, ∀ j ∈ Set.Iic s, 0 < cell t i j g := by
    apply (eventually_all_finite (Set.finite_Icc 1 K)).2
    intro i hi
    apply (eventually_all_finite (Set.finite_Iic s)).2
    intro j hj
    apply (cell_lim hr tendsto_id i j g).eventually_const_lt
    rw [eg]
    exact add_pos_of_nonneg_of_pos (hw.2 i hi.1 j hj)
      (mul_pos he (hstrict i hi.1 (hi.2.trans (le_max_right _ _)) j hj))
  filter_upwards [pre, hb] with t ht bt
  intro i hi j hj
  by_cases hk : i ≤ K
  · exact ht i ⟨hi,hk⟩ j hj
  rw [eg]
  rcases le_total N i with hiN | hiN
  · exact (hab haε bt).1 i hiN j hj
  · exact (hab haε bt).2 i ⟨le_of_not_ge hk,hiN⟩ j hj

end Threshold
