import ExactWindowCover
import ExactProfile
import ExactTransfer

/-! A non-summable profile gives a single compact Kakeya set with zero
Hausdorff measure, using finite covers of arbitrarily small total cost. -/

noncomputable section
namespace ExactGauge

private theorem cost_le (w S d D y : ℝ) (hw : 0 < w) (hs : 0 < S)
    (hd : 0 < d) (hD : 0 < D) (hcheap : w*y ≤ 2*D*d^2) :
    1000000 * (w/S)^2 * y / (D*d^2) ≤ (2000000/S) * (w/S) := by
  field_simp
  nlinarith only [hcheap, mul_le_mul_of_nonneg_left hcheap hw.le]

private theorem use_packet (h : ℝ → ℝ) (hh : ∀ d, 0 ≤ d → 0 ≤ h d)
    (t : ℕ → ℝ) (ht : ∀ i, |t i| ≤ 2)
    (s : Finset ℕ) (n : ℕ) (hp : Packet (weight h) n s)
    (u : ℕ → ℝ) (hpart : ∀ x ∈ Set.Icc (0:ℝ) 1, ∃ j ∈ s,
      x ∈ Set.Icc (u j) (u j + lengthAt (weight h) s j))
    (hf : ∀ j ∈ s, Focus t j (u j) (lengthAt (weight h) s j))
    (δ : ℝ) (hd : top n ≤ δ) :
    Fine (Needle.graphs t) h δ (2000000 / ((n:ℝ)+1)) := by
  let S := ∑ j ∈ s, weight h j
  let L := lengthAt (weight h) s
  have hs : 0 < S := packet_pos hp
  let E := Needle.graphs t
  let A := fun j : s => Needle.Slab E (u j.val) (L j.val)
  have hu : ∀ p ∈ E, ∃ j : s, p ∈ A j := by
    intro p hpe
    obtain ⟨j, hj, hm⟩ := hpart p.1 (Needle.graphs_x t p hpe)
    exact ⟨⟨j, hj⟩, hpe, hm⟩
  have hw (i : s) : Fine (A i) h δ ((2000000 / S) * L i.val) := by
    let j := i.val
    have hj : j ∈ s := i.property
    obtain ⟨hnj, hj₂, hc⟩ := hp.2.2 j hj
    have hD : 0 < (depth j:ℝ) := by exact_mod_cast depth_pos j
    have hlen : 1 / (depth j:ℝ) ≤ L j := by
      change 1 / (depth j:ℝ) ≤ weight h j / S
      rw [div_le_div_iff₀ hD hs, one_mul]
      exact hp.2.1.trans ((div_le_iff₀ hD).mp hc)
    obtain ⟨d, hl, hδ, hcheap⟩ := bargain hh j
    have hd' := (bot_pos _).trans_le hl
    have hb := window_cover t ht j (u j) (L j) d δ h hj₂ hlen hd'
      (hδ.trans ((top_anti hnj).trans hd)) hδ (hh d hd'.le) (hf j hj)
    exact fine_mono hb (cost_le _ _ _ _ _ (weight_pos hh j) hs hd' hD hcheap)
  apply fine_mono (join_fine E A h δ (fun i => (2000000/S) * L i.val) hu hw)
  have hsum : ∑ j : s, L j.val = 1 := by
    rw [← Finset.sum_subtype s (fun _ => Iff.rfl) L]
    exact lengths_sum hp
  rw [← Finset.mul_sum, hsum, mul_one]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hp.1

theorem upper (h : ℝ → ℝ) (hg : Gauge h) (hs : ¬Summable (weight h)) :
    ∃ s, Kakeya s ∧ NullCost s h := by
  have hh : ∀ d, 0 ≤ d → 0 ≤ h d := by
    intro d hd
    have he := hg.2.1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hd) hd
    rwa [hg.1] at he
  obtain ⟨A, hp, huniq⟩ := allocate (weight h) (weight_pos hh) (weight_le hh) hs
  obtain ⟨u, hu, hpart⟩ := partitions _ (weight_pos hh) A hp
  obtain ⟨t, ht, hf⟩ := focus_all _ (weight_pos hh) A hp huniq u hu
  have hK := tracks_kakeya _ (Needle.graphs_compact t ht) (Needle.graphs_tracks t ht)
  refine ⟨_, hK, null_of_fine _ h hg ?_⟩
  intro δ ε hδ hε
  obtain ⟨b, hb⟩ := top_small δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (4000000 / ε)
  let n := m + b
  have hδ' : top n ≤ δ := (top_anti (Nat.le_add_left _ _)).trans hb.le
  have hc := use_packet h hh t ht (A n) n (hp n) (u n) (hpart n) (hf n) δ hδ'
  apply fine_mono (fine_swap _ h _ _ hc)
  rw [← add_div, div_le_iff₀ (by positivity)]
  have hn : (m:ℝ) ≤ n := by exact_mod_cast Nat.le_add_right _ _
  nlinarith [(div_lt_iff₀ hε).mp hm]

end ExactGauge
