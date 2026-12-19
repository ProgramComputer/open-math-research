import ExactRates

/-! Allocate disjoint families of bands to successive finite covers.
No ordering or regularity of the chosen weights is assumed. -/

noncomputable section
open Finset Filter

namespace ExactGauge

def Packet (w : ℕ → ℝ) (n : ℕ) (s : Finset ℕ) : Prop :=
  (n:ℝ) + 1 ≤ ∑ j ∈ s, w j ∧ (∑ j ∈ s, w j) ≤ (n:ℝ) + 2 ∧
  ∀ j ∈ s, n ≤ j ∧ 2 ≤ j ∧ ((n:ℝ) + 2) / depth j ≤ w j

private theorem truncate (w : ℕ → ℝ) (hu : ∀ j, w j ≤ 1)
    (a : ℝ) (ha : 0 < a) (s : Finset ℕ) (hs : a ≤ ∑ j ∈ s, w j) :
    ∃ t ⊆ s, a ≤ ∑ j ∈ t, w j ∧ (∑ j ∈ t, w j) ≤ a + 1 := by
  classical
  let good := s.powerset.filter (fun t => a ≤ ∑ j ∈ t, w j)
  have hsg : s ∈ good := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hs⟩
  obtain ⟨t, ht, hm⟩ := exists_min_image good Finset.card ⟨s, hsg⟩
  obtain ⟨hts, ht'⟩ := mem_filter.mp ht
  have hne : t.Nonempty := by
    by_contra! he
    simp [he, ha.not_ge] at ht'
  obtain ⟨i, hi⟩ := hne
  refine ⟨t, mem_powerset.mp hts, ht', ?_⟩
  have her : (∑ j ∈ t.erase i, w j) < a := by
    by_contra! hg
    have h := hm (t.erase i) (mem_filter.mpr ⟨mem_powerset.mpr
      ((erase_subset _ _).trans (mem_powerset.mp hts)), hg⟩)
    exact (card_erase_lt_of_mem hi).not_ge h
  rw [← sum_erase_add _ w hi]
  exact add_le_add her.le (hu i)

private theorem packet_after (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) (hu : ∀ j, w j ≤ 1)
    (hd : ¬Summable w) (n b : ℕ) :
    ∃ t : Finset ℕ, Packet w n t ∧ ∀ j ∈ t, b ≤ j := by
  classical
  let m := n+b+2
  let err (j : ℕ) := ((n:ℝ) + 2) / depth j
  have he : Summable err := by
    have ho := (summable_geometric_of_lt_one (r := (1:ℝ)/3) (by norm_num)
      (by norm_num)).mul_left ((n:ℝ)+2)
    simpa [err, depth, div_eq_mul_inv] using ho
  have he0 (j : ℕ) : 0 ≤ err j := by unfold err; positivity
  have hlim := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j => (hw j).le)).mp hd
  obtain ⟨k, hk, hm⟩ := ((hlim.eventually
    (eventually_ge_atTop ((∑ j ∈ range m, w j) + (n+1:ℝ) + ∑' j, err j))).and
      (eventually_ge_atTop m)).exists
  let s := (Ico m k).filter (fun j => err j ≤ w j)
  have hsub : ∑ j ∈ Ico m k, w j ≤ (∑ j ∈ s, w j) + ∑' j, err j := by
    refine le_trans ?_ (add_le_add le_rfl (he.sum_le_tsum (Ico m k) (fun j _ => he0 j)))
    unfold s
    rw [sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    split
    · exact le_add_of_nonneg_right (he0 j)
    · simp only [zero_add]; linarith
  have hs : (n:ℝ)+1 ≤ ∑ j ∈ s, w j := by
    have hk' : (∑ j ∈ range m, w j) + (n+1:ℝ) + ∑' j, err j ≤ ∑ j ∈ range k, w j := hk
    rw [← sum_range_add_sum_Ico w hm] at hk'
    linarith
  obtain ⟨t, ht, ht₁, ht₂⟩ := truncate w hu _ (by positivity) s hs
  have hmem (j : ℕ) (hj : j ∈ t) : n+b+2 ≤ j ∧ err j ≤ w j := by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp (ht hj)
    exact ⟨(mem_Ico.mp h₁).1, h₂⟩
  refine ⟨t, ⟨ht₁, by linarith, ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨h₁, h₂⟩ := hmem j hj
    exact ⟨by omega, by omega, h₂⟩
  · intro j hj
    have := (hmem j hj).1
    omega

theorem allocate (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) (hu : ∀ j, w j ≤ 1)
    (hd : ¬Summable w) :
    ∃ A : ℕ → Finset ℕ, (∀ n, Packet w n (A n)) ∧
      ∀ n n' j, j ∈ A n → j ∈ A n' → n = n' := by
  choose t ht hb using packet_after w hw hu hd
  let b : ℕ → ℕ := Nat.rec 0 (fun n v => v + 1 + (t n v).sup id)
  have hinc : StrictMono b := by
    apply strictMono_nat_of_lt_succ
    intro n
    change b n < b n + 1 + (t n (b n)).sup id
    omega
  have hs (n n' j : ℕ) (h : n < n') (hj : j ∈ t n (b n)) (hj' : j ∈ t n' (b n')) :
      False := by
    have hj₁ : j ≤ (t n (b n)).sup id := le_sup (f := id) hj
    have hj₂ : b n' ≤ j := hb n' (b n') j hj'
    have hj₃ : b n + 1 + (t n (b n)).sup id ≤ b n' :=
      hinc.monotone (show n+1 ≤ n' from h)
    omega
  refine ⟨fun n => t n (b n), fun n => ht n (b n), ?_⟩
  intro n n' j hj hj'
  rcases lt_trichotomy n n' with h | h | h
  · exact (hs n n' j h hj hj').elim
  · assumption
  · exact (hs n' n j h hj' hj).elim

end ExactGauge
