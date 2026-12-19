import ExactDensity
import ExactRates

/-! A finite cover of bounded cost cannot contain all the grids of racing samples. -/

noncomputable section
namespace ExactGauge

private theorem band_estimate (hi : Incidence) {N : ℕ} (p : Samples N → Pt)
    (hN : 0 < N) (hp : Racing N p) (j : ℕ) (hm : 2^(9 * depth j) ≤ N)
    (S : Finset (Samples N)) {ι : Type} (E : Finset ι)
    (c : ι → Pt) (d : ι → ℝ) (h : ℝ → ℝ) (v : ℝ)
    (hb : ∀ i ∈ E, bot j ≤ d i)
    (hg : ∀ i ∈ E, (depth j : ℝ)*d i^2 ≤ 2*v*h (d i))
    (cov : ∀ x ∈ S, ∃ i ∈ E, Near (p x) (c i) (d i)) :
    ((S.card : ℝ) / (N:ℝ)^2)^2 ≤ 320000000*v*(∑ i ∈ E, h (d i)) := by
  have hT : 0 < meshes j := by unfold meshes; positivity
  have hd : (1:ℝ) ≤ depth j := by exact_mod_cast depth_pos j
  have hf : ∀ i ∈ E, 1 ≤ meshes j * d i := by
    intro i hi
    rw [mul_comm]
    exact (div_le_iff₀ hT).mp (hb i hi)
  have he : energy N p (meshes j) * (meshes j)^2 ≤
      10000000 * (depth j : ℝ) * (N:ℝ)^4 := by
    refine (hi N (9 * depth j) p hN hm hp).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hsum : (depth j : ℝ) * (∑ i ∈ E, d i ^ 2) ≤ 2*v*(∑ i ∈ E, h (d i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hg
  rw [div_pow, ← pow_mul, div_le_iff₀ (by positivity)]
  calc
    _ ≤ _ := pixel_density p (meshes j) hT S E c d hf cov
    _ ≤ 16 * (∑ i ∈ E, d i ^ 2) * (10000000 * (depth j : ℝ) * (N:ℝ)^4) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = (depth j : ℝ) * (∑ i ∈ E, d i ^ 2) * (160000000 * (N:ℝ)^4) := by ring
    _ ≤ 2*v*(∑ i ∈ E, h (d i)) * (160000000 * (N:ℝ)^4) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by ring

private theorem charge (x C u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : x^2 ≤ 320000000*v*u) :
    2*C*x ≤ u + 320000000*C^2*v := by
  by_contra! hx
  have h₁ := pow_lt_pow_left₀ hx (by positivity) (show 2 ≠ (0:ℕ) by decide)
  have h₂ := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*C^2 by positivity)
  linarith only [h₁, h₂, sq_nonneg (u - 320000000*C^2*v)]

private theorem tail_bound (w : ℕ → ℝ) (hs : Summable w) (C : ℝ) (hC : 0 < C) :
    ∃ n : ℕ, ∀ J : Finset ℕ, (∀ j ∈ J, n ≤ j) →
      (∑ j ∈ J, w j) < 1/2 ∧ 320000000*C^2*(∑ j ∈ J, w j) < C := by
  have hK : 0 < 320000000*C^2 := by positivity
  have hm : 0 < min (1/2 : ℝ) (C/(320000000*C^2)) := lt_min (by norm_num) (by positivity)
  obtain ⟨F, hF⟩ := summable_iff_vanishing.mp hs _ (gt_mem_nhds hm)
  obtain ⟨n, hn⟩ := F.exists_nat_subset_range
  refine ⟨n, fun J hJ => ?_⟩
  have hJF : Disjoint J F := Finset.disjoint_left.mpr (by
    intro a ha hb
    exact (Finset.mem_range.mp (hn hb)).not_ge (hJ a ha))
  have ht : (∑ j ∈ J, w j) < min (1/2 : ℝ) (C/(320000000*C^2)) := hF J hJF
  obtain ⟨ha,hb⟩ := lt_min_iff.mp ht
  exact ⟨ha, by rw [mul_comm]; exact (lt_div_iff₀ hK).mp hb⟩

/-- A summable band weight forces unbounded covering cost, given the incidence bound. -/
theorem lower (hi : Incidence) (h : ℝ → ℝ) (w : ℕ → ℝ)
    (hh : ∀ d, 0 ≤ d → 0 ≤ h d) (hw : ∀ j, 0 ≤ w j)
    (hc : ∀ j d, bot j ≤ d → d ≤ top j → w j < 1/2 → (depth j : ℝ)*d^2 ≤ 2*w j*h d)
    (hs : Summable w) (s : Set Pt)
    (hr : ∀ N : ℕ, 0 < N → ∃ p : Samples N → Pt, Racing N p ∧ ∀ x, p x ∈ s) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → Box s h δ C := by
  classical
  rintro ⟨C, hC, hbox⟩
  obtain ⟨n, hn⟩ := tail_bound w hs C hC
  obtain ⟨ι, inst, c, d, hd, hcov, hcost⟩ := hbox (top n) (top_pos n)
  -- Each box belongs to one band. Only finitely many bands occur.
  have hb (i : ι) := in_band (d i) n (hd i).1 (hd i).2
  let b (i : ι) := (hb i).choose
  have hband (i : ι) : n ≤ b i ∧ bot (b i) ≤ d i ∧ d i ≤ top (b i) := (hb i).choose_spec
  let J := Finset.univ.image b
  have memJ (i : ι) : b i ∈ J := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨hwJ, hwt⟩ := hn J (by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact (hband i).1)
  have hsmall (j) (hj : j ∈ J) : w j < 1/2 :=
    (Finset.single_le_sum (f := w) (fun k _ => hw k) hj).trans_lt hwJ
  let N := J.sup (fun j => 2^(9 * depth j)) + 1
  have hN : 0 < N := Nat.succ_pos _
  have hlarge (j) (hj : j ∈ J) : 2^(9 * depth j) ≤ N :=
    Nat.le_succ_of_le (Finset.le_sup (f := fun k => 2^(9 * depth k)) hj)
  obtain ⟨p, hp, hps⟩ := hr N hN
  -- Assign each sample to one of its covering boxes, then partition by band.
  let a (x : Samples N) := (hcov (p x) (hps x)).choose
  have ha (x : Samples N) : Near (p x) (c (a x)) (d (a x)) := (hcov (p x) (hps x)).choose_spec
  let E (j : ℕ) := Finset.univ.filter (fun i => b i = j)
  let S (j : ℕ) := Finset.univ.filter (fun x => b (a x) = j)
  let cost (j : ℕ) := ∑ i ∈ E j, h (d i)
  let mass (j : ℕ) := ((S j).card : ℝ) / (N:ℝ)^2
  have htot : (∑ j ∈ J, cost j) ≤ C := by
    have hpart : (∑ j ∈ J, cost j) = ∑ i, h (d i) :=
      Finset.sum_fiberwise_of_maps_to (g := b) (fun i _ => memJ i) (fun i => h (d i))
    exact hpart.trans_le hcost
  have hone : (∑ j ∈ J, mass j) = 1 := by
    have hpart : (∑ j ∈ J, ∑ _x ∈ S j, (1:ℝ)) = ∑ _x : Samples N, (1:ℝ) :=
      Finset.sum_fiberwise_of_maps_to (g := fun x => b (a x))
        (fun x _ => memJ (a x)) (fun _ => (1:ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Samples, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hpart
    unfold mass
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, hpart, ← sq, div_self (by positivity)]
  have hcharge (j) (hj : j ∈ J) :
      2*C*mass j ≤ cost j + 320000000*C^2*w j := by
    refine charge _ _ _ _ (Finset.sum_nonneg (fun i _ => hh _ (hd i).1.le)) (hw j) ?_
    have hbnd (i) (hij : i ∈ E j) : bot j ≤ d i ∧ d i ≤ top j := by
      rw [← (Finset.mem_filter.mp hij).2]
      exact (hband i).2
    refine band_estimate hi p hN hp j (hlarge j hj) (S j) (E j) c d h (w j)
      (fun i hi => (hbnd i hi).1) (fun i hi =>
        hc j _ (hbnd i hi).1 (hbnd i hi).2 (hsmall j hj)) ?_
    intro x hx
    exact ⟨a x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, ha x⟩
  have hsum := Finset.sum_le_sum hcharge
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hone] at hsum
  linarith only [hsum, htot, hwt]

#print axioms lower

end ExactGauge
