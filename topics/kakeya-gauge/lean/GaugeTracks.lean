import GaugeDefs
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
The signs of the dyadic digits encode all slopes in the closed unit interval
centred at zero. The same digits determine the intercept of each segment.
-/

noncomputable section
namespace Needle

private def wt (i : ℕ) : ℝ := 1 / 2 / (2 : ℝ) ^ i

private lemma weights : HasSum wt 1 := hasSum_geometric_two' 1

private lemma wt_nonneg (i : ℕ) : 0 ≤ wt i := by
  unfold wt
  positivity

private def sDigit (b : Fin 2) : ℝ := 2 * (b.val : ℝ) - 1

private lemma abs_digit (b : Fin 2) : |sDigit b| = 1 := by
  rcases show b.val = 0 ∨ b.val = 1 by omega with h | h <;> norm_num [sDigit, h]

private def piece (t : ℕ → ℝ) (i : ℕ) (b : Fin 2) (x : ℝ) : ℝ :=
  wt i * sDigit b * (x - t i)

private lemma abs_piece (t : ℕ → ℝ) (i : ℕ) (b : Fin 2) (x : ℝ) :
    |piece t i b x| = wt i * |x - t i| := by
  rw [piece, abs_mul, abs_mul, abs_digit, mul_one, abs_of_nonneg (wt_nonneg i)]

private lemma bounded_piece {t : ℕ → ℝ} (ht : ∀ i, |t i| ≤ 2) (i : ℕ) (b : Fin 2)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖piece t i b x‖ ≤ wt i * 3 := by
  rw [Real.norm_eq_abs, abs_piece]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
    rw [abs_of_nonneg hx.1]
    linarith [hx.2, ht i])) (wt_nonneg i)

private lemma summable_pieces {t : ℕ → ℝ} (ht : ∀ i, |t i| ≤ 2)
    (w : ℕ → Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun i => piece t i (w i) x) :=
  Summable.of_norm_bounded (weights.mul_right 3).summable
    (fun i => bounded_piece ht i (w i) hx)

/-- The set of all segments encoded by the same sequence of foci. -/
def graphs (t : ℕ → ℝ) : Set (ℝ × ℝ) :=
  Set.range (fun z : (Set.Icc (0 : ℝ) 1) × (ℕ → Fin 2) =>
    (z.1.val, ∑' i, piece t i (z.2 i) z.1.val))

theorem graphs_x (t : ℕ → ℝ) (p : ℝ × ℝ) (hp : p ∈ graphs t) :
    p.1 ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨z, rfl⟩ := hp
  exact z.1.property

theorem graphs_compact (t : ℕ → ℝ) (ht : ∀ i, |t i| ≤ 2) : IsCompact (graphs t) := by
  apply isCompact_range
  refine (continuous_subtypeVal.comp continuous_fst).prodMk ?_
  refine continuous_tsum ?_ (weights.mul_right 3).summable
    (fun i z => bounded_piece ht i (z.2 i) z.1.property)
  intro i
  have hd : Continuous sDigit := continuous_of_discreteTopology
  unfold piece
  fun_prop

private lemma all_slopes (m : ℝ) (hm : |m| ≤ 1) :
    ∃ w : ℕ → Fin 2, HasSum (fun i => wt i * sDigit (w i)) m := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hm
  have hx : (m + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨w, _, hw⟩ := Real.ofDigits_SurjOn (b := 2) (by decide) hx
  have hw' : HasSum (Real.ofDigitsTerm w) ((m + 1) / 2) := by
    rw [← hw]
    exact Real.summable_ofDigitsTerm.hasSum
  refine ⟨w, ?_⟩
  have hs := (hw'.mul_left 2).sub weights
  rw [show 2 * ((m + 1) / 2) - 1 = m by ring] at hs
  refine hs.congr_fun ?_
  intro i
  simp only [wt, sDigit, Real.ofDigitsTerm, Nat.cast_ofNat, pow_succ]
  field_simp

theorem graphs_tracks (t : ℕ → ℝ) (ht : ∀ i, |t i| ≤ 2) : Tracks (graphs t) := by
  intro m hm
  obtain ⟨w, hw⟩ := all_slopes m hm
  have h₀ := (summable_pieces ht w (x := 0) ⟨le_rfl, zero_le_one⟩).hasSum
  refine ⟨∑' i, piece t i (w i) 0, ?_⟩
  intro x hx
  refine ⟨(⟨x, hx⟩, w), Prod.ext rfl ?_⟩
  change (∑' i, piece t i (w i) x) = m * x + _
  apply HasSum.tsum_eq
  refine ((hw.mul_right x).add h₀).congr_fun ?_
  intro i
  unfold piece
  ring

/-! A prefix records the first k signs. -/

private def asBit (b : Bool) : Fin 2 := if b then 1 else 0

private lemma recover_bit (b : Fin 2) : asBit (decide (b = 1)) = b := by
  revert b
  decide

private def partialLine (t : ℕ → ℝ) (k : ℕ) (w : Fin k → Bool) (x : ℝ) : ℝ :=
  ∑ i : Fin k, piece t i.val (asBit (w i)) x

private lemma partial_lipschitz (t : ℕ → ℝ) (k : ℕ) (w : Fin k → Bool) (x y : ℝ) :
    |partialLine t k w x - partialLine t k w y| ≤ |x - y| := by
  unfold partialLine
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ = (∑ i : Fin k, wt i.val) * |x - y| := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i _
      unfold piece
      rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_mul, abs_digit,
        mul_one, abs_of_nonneg (wt_nonneg _)]
    _ ≤ |x - y| := by
      rw [Fin.sum_univ_eq_sum_range wt]
      have hsum := weights.summable.sum_le_tsum (Finset.range k) (fun i _ => wt_nonneg i)
      rw [weights.tsum_eq] at hsum
      exact mul_le_of_le_one_left (abs_nonneg _) hsum

private lemma tail_majorant (k : ℕ) (a : ℝ) :
    HasSum (fun i : ℕ => wt (i+k) * (16 * a * (3/2:ℝ)^i)) (32 * a / 2^k) := by
  have hs := (hasSum_geometric_of_lt_one (r := (3/4:ℝ)) (by norm_num)
    (by norm_num)).mul_left (8 * a / 2^k)
  rw [show (8 * a / 2^k) * (1 - (3/4:ℝ))⁻¹ = 32 * a / 2^k by ring] at hs
  refine hs.congr_fun ?_
  intro i
  unfold wt
  rw [pow_add, div_pow, div_pow, show (4:ℝ)^i = 2^i * 2^i by rw [← mul_pow]; norm_num]
  field_simp
  ring

/-- Each possible prefix gives one line of slope at most one in magnitude.
The hypothesis on the foci bounds the discarded tail by a geometric series. -/
theorem prefixes (t : ℕ → ℝ) (ht : ∀ i, |t i| ≤ 2) (k : ℕ) :
    ∃ f : (Fin k → Bool) → ℝ → ℝ,
      (∀ w x y, |f w x - f w y| ≤ |x-y|) ∧
      ∀ (p : ℝ × ℝ), p ∈ graphs t → ∀ a : ℝ, 0 < a →
        (∀ i : ℕ, |p.1 - t (k+i)| ≤ 16 * a * (3/2:ℝ)^i) →
        ∃ w, |p.2 - f w p.1| ≤ 32 * a / 2^k := by
  refine ⟨partialLine t k, partial_lipschitz t k, ?_⟩
  rintro _ ⟨⟨x, w⟩, rfl⟩ a _ hfocus
  refine ⟨fun i : Fin k => decide (w i.val = 1), ?_⟩
  change |(∑' i, piece t i (w i) x.val) - partialLine t k _ x.val| ≤ _
  let g := fun i => piece t i (w i) x.val
  have hline : partialLine t k (fun i => decide (w i.val = 1)) x.val =
      ∑ i ∈ Finset.range k, g i := by
    unfold partialLine
    simp only [recover_bit]
    exact Fin.sum_univ_eq_sum_range g k
  rw [hline, ← (summable_pieces ht w x.property).sum_add_tsum_nat_add k,
    add_sub_cancel_left, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (tail_majorant k a) ?_
  intro i
  rw [Real.norm_eq_abs, abs_piece]
  refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg _)
  rw [Nat.add_comm i k]
  exact hfocus i

end Needle
