import GaugeBlocks
import GaugeGrowth
import GaugeCell
import GaugeUnion
import GaugeTracks

/-! The same set admits covers at arbitrarily small total cost, including the
critical iterated logarithm. Every block covers only its assigned window. -/

namespace Needle

private theorem sweep (t : ℕ → ℝ) (ht : ∀ i, |t i| ≤ 2)
    (u a δ : ℝ) (D M : ℕ) (hD : 0 < D) (hM : 0 < M)
    (hd : D ≤ 3^(2*M)) (ha : 0 < a) (hlo : 1 / (D : ℝ)^2 ≤ a)
    (hs : 256*a ≤ δ) (ho : 256*a ≤ 1)
    (hf : ∀ i : ℕ, i < 2*D → t (D+i) = u + i*a) (l : Fin D) :
    Cheap (Slab (graphs t) (u + l.val*a) a) δ (100000000 * a^2 * D * M) := by
  let k := D + l.val
  have hk : k ≤ 2*D := by unfold k; omega
  apply cell (graphs t) k D M _ a δ ha hlo hs ho hD hk hM hd
  obtain ⟨f, hlip, htail⟩ := prefixes t ht k
  refine ⟨f, hlip, ?_⟩
  rintro p ⟨hp, hl, hr⟩
  apply htail p hp a ha
  intro i
  by_cases hi : l.val + i < 2*D
  · rw [show k + i = D + (l.val + i) by unfold k; omega, hf _ hi]
    push_cast
    apply le_trans _ (tail_near i a ha)
    rw [abs_le]
    constructor <;> nlinarith [show (0:ℝ) ≤ i * a by positivity]
  · apply le_trans _ (tail_far i D (by omega) a ha hlo hD)
    obtain ⟨hx, hy⟩ := graphs_x t p hp
    obtain ⟨h₁, h₂⟩ := abs_le.mp (ht (k+i))
    rw [abs_le]
    constructor <;> linarith

private theorem window (t : ℕ → ℝ) (ht : ∀ i, |t i| ≤ 2) (aim : Aimed t)
    (n r j : ℕ) (hr : r < n) (hj : j < count n r)
    (δ : ℝ) (hδ : 256 / (n:ℝ) ≤ δ) (hn : 256 ≤ (n:ℝ)) :
    Cheap (Slab (graphs t) (left n r j) (1 / n / count n r)) δ
      (100000000 / (n:ℝ) / n / count n r) := by
  let M := count n r
  let D := depth M j
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hm : 0 < M := by unfold M count; positivity
  have hd : 0 < D := by unfold D depth; positivity
  have hm₀ : (0 : ℝ) < M := by exact_mod_cast hm
  have hd₀ : (0 : ℝ) < D := by exact_mod_cast hd
  have hm₁ : (1 : ℝ) ≤ M := by exact_mod_cast hm
  have hd₁ : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hmd : (n:ℝ)*M ≤ D := by exact_mod_cast deep (count_le n r) j
  have hpow : D ≤ 3 ^ (2*M) := by
    change j < M at hj
    unfold D depth
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply partition_slab _ _ _ _ _ D hd (by positivity)
  intro l
  let a : ℝ := 1 / (n:ℝ) / M / D
  have ha : 0 < a := by unfold a; positivity
  have hlo : 1 / (D:ℝ)^2 ≤ a := by
    unfold a
    rw [div_div, div_div, sq, ← mul_assoc]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hmd hd₀.le)
  have hs : 256*a ≤ 256 / (n:ℝ) := by
    have h : a ≤ 1 / (n:ℝ) :=
      (div_le_self (by positivity) hd₁).trans (div_le_self (by positivity) hm₁)
    calc
      _ ≤ 256 * (1 / (n:ℝ)) := by gcongr
      _ = _ := by ring
  have ho : 256 / (n:ℝ) ≤ 1 := (div_le_one hn₀).mpr hn
  have cost : 100000000 / (n:ℝ) / n / M / D = 100000000*a^2*D*M := by
    unfold a
    field_simp
  rw [cost]
  exact sweep t ht _ a δ D M hd hm hpow ha hlo (hs.trans hδ) (hs.trans ho)
    (fun i hi => aim n r j i hr hj hi) l

theorem covers (t : ℕ → ℝ) (ht : ∀ i, |t i| ≤ 2) (aim : Aimed t)
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) : Cheap (graphs t) δ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 256 (max (256 / δ) (100000000 / ε)))
  obtain ⟨hn₁, hn₂⟩ := max_lt_iff.mp hn
  obtain ⟨hnδ, hnε⟩ := max_lt_iff.mp hn₂
  have hn₀ : (0 : ℝ) < n := by linarith
  have hn' : 0 < n := by exact_mod_cast hn₀
  have hs : 256 / (n:ℝ) ≤ δ := by
    rw [div_le_iff₀ hn₀, mul_comm]
    exact ((div_lt_iff₀ hδ).mp hnδ).le
  have hc : 100000000 / (n:ℝ) ≤ ε := by
    rw [div_le_iff₀ hn₀, mul_comm]
    exact ((div_lt_iff₀ hε).mp hnε).le
  have h : Cheap (Slab (graphs t) 0 1) δ (100000000 / n) := by
    apply partition_slab _ _ _ _ _ n hn' zero_lt_one
    intro r
    rw [zero_add]
    apply partition_slab _ _ _ _ _ (count n r.val) (by unfold count; positivity) (by positivity)
    intro j
    exact window t ht aim n r.val j.val r.isLt j.isLt δ hs hn₁.le
  obtain ⟨ι, inst, c, d, hd, he, hb⟩ := h
  exact ⟨ι, inst, c, d, hd, fun p hp => he p ⟨hp, by simpa using graphs_x t p hp⟩,
    hb.trans hc⟩

end Needle
