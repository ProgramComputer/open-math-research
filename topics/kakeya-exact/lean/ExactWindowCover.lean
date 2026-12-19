import ExactWindows
import ExactCell
import GaugeGrowth
import GaugeTracks

/-! A whole window can be covered using a chosen diameter in its band.
Only h of that diameter is charged, even when h is very irregular. -/

noncomputable section
namespace ExactGauge

theorem join_fine {ι : Type} [Fintype ι] (s : Set Pt) (A : ι → Set Pt)
    (h : ℝ → ℝ) (δ : ℝ) (C : ι → ℝ) (u : ∀ p ∈ s, ∃ j, p ∈ A j)
    (hf : ∀ j, Fine (A j) h δ (C j)) : Fine s h δ (∑ j, C j) := by
  choose B inst c d hdiam hcover hcost using hf
  let fam (j : ι) : Fintype (B j) := inst j
  refine ⟨Σ j, B j, inferInstance, fun i => c i.1 i.2, fun i => d i.1 i.2,
    fun i => hdiam i.1 i.2, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj⟩ := u p hp
    obtain ⟨i, hi⟩ := hcover j p hj
    exact ⟨⟨j, i⟩, hi⟩
  · rw [Fintype.sum_sigma]
    exact Finset.sum_le_sum fun j _ => hcost j

theorem fine_mono {s : Set Pt} {h : ℝ → ℝ} {δ A B : ℝ}
    (hA : Fine s h δ A) (hAB : A ≤ B) : Fine s h δ B := by
  obtain ⟨ι, t, c, d, hd, hcov, hcost⟩ := hA
  exact ⟨ι, t, c, d, hd, hcov, hcost.trans hAB⟩

private theorem depth_growth (D : ℕ) (hD : 4 ≤ D) : (D:ℝ)^2 ≤ 2^D := by
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    have hi' : (4:ℝ) ≤ i := by exact_mod_cast hi
    push_cast
    rw [pow_succ (2:ℝ)]
    nlinarith

private theorem scale_fit (D k : ℕ) (hD : 4 ≤ D) (hk : k ≤ 2*D)
    (a : ℝ) (ha : 1 / (D:ℝ)^2 ≤ a) : 1 / (2:ℝ)^(3*D) ≤ a / 2^k := by
  have hp : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  apply le_trans _ (div_le_div_of_nonneg_right ha (show 0 ≤ (2:ℝ)^k by positivity))
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ (2:ℝ)^D * 2^k := mul_le_mul_of_nonneg_right (depth_growth D hD) (by positivity)
    _ = (2:ℝ)^(D+k) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

private theorem focused_cell (t : ℕ → ℝ) (ht : ∀ i, |t i| ≤ 2)
    (j : ℕ) (u L d δ : ℝ) (h : ℝ → ℝ) (hD : 4 ≤ depth j)
    (ha : 0 < L / depth j) (hlo : 1 / (depth j : ℝ)^2 ≤ L / depth j)
    (hd : 0 < d) (hδ : d ≤ δ) (hd' : d ≤ top j) (hh : 0 ≤ h d)
    (hf : Focus t j u L) (l : Fin (depth j)) :
    Fine (Needle.Slab (Needle.graphs t) (u + l.val * (L / depth j)) (L / depth j))
      h δ (1000000 * (L / depth j / d)^2 * h d) := by
  let D := depth j
  let a := L / depth j
  let k := D + l.val
  have hk : k ≤ 2*D := by unfold k D; omega
  apply local_cell (Needle.graphs t) k _ _ _ _ _ ha hd hδ
    (hd'.trans (scale_fit D k hD hk a hlo)) hh
  obtain ⟨f, hlip, htail⟩ := Needle.prefixes t ht k
  refine ⟨f, hlip, ?_⟩
  rintro p ⟨hp, hl, hr⟩
  apply htail p hp a ha
  intro i
  by_cases hi : l.val + i < 2*depth j
  · rw [show k + i = depth j + (l.val + i) by unfold k D; omega, hf _ hi]
    push_cast
    apply le_trans _ (Needle.tail_near i a ha)
    rw [abs_le]
    unfold a
    constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) ha.le]
  · apply le_trans _ (Needle.tail_far i (depth j) (by omega) a ha hlo (depth_pos j))
    obtain ⟨hx, hy⟩ := Needle.graphs_x t p hp
    obtain ⟨h₁, h₂⟩ := abs_le.mp (ht (k+i))
    rw [abs_le]
    constructor <;> linarith

theorem window_cover (t : ℕ → ℝ) (ht : ∀ i, |t i| ≤ 2)
    (j : ℕ) (u L d δ : ℝ) (h : ℝ → ℝ) (hj : 2 ≤ j)
    (hL : 1 / (depth j:ℝ) ≤ L)
    (hd : 0 < d) (hδ : d ≤ δ) (hd' : d ≤ top j) (hh : 0 ≤ h d)
    (hf : Focus t j u L) :
    Fine (Needle.Slab (Needle.graphs t) u L) h δ
      (1000000 * L^2 * h d / (depth j * d^2)) := by
  have hD : 4 ≤ depth j :=
    le_trans (by decide : 4 ≤ 3^2) (Nat.pow_le_pow_right (by decide) hj)
  have hD' := depth_pos j
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  let a := L / depth j
  have ha : 0 < a := by unfold a; positivity
  have hlo : 1 / (depth j : ℝ)^2 ≤ a := by
    unfold a
    rw [sq, ← div_div]
    exact div_le_div_of_nonneg_right hL (by positivity)
  let E := Needle.graphs t
  have hu : ∀ p ∈ Needle.Slab E u L, ∃ l : Fin (depth j),
      p ∈ Needle.Slab E (u + l.val * a) a := by
    intro p hp
    have hx : p.1 ∈ Set.Icc u (u + depth j * a) := by
      unfold a
      rw [mul_div_cancel₀ _ (by positivity)]
      exact hp.2
    obtain ⟨l, hl⟩ := Needle.grid p.1 u a (depth j) hD' ha hx
    exact ⟨l, hp.1, hl⟩
  have cover := join_fine (Needle.Slab E u L)
    (fun l : Fin (depth j) => Needle.Slab E (u + l.val * a) a) h δ
    (fun _ => 1000000 * (a/d)^2 * h d) hu
    (focused_cell t ht j u L d δ h hD ha hlo hd hδ hd' hh hf)
  apply fine_mono cover
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold a
  apply le_of_eq
  field_simp

end ExactGauge
