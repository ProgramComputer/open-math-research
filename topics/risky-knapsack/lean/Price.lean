import Potential
import Means

noncomputable section
open MeasureTheory
namespace Risky.Game
variable {n : ℕ} (G : Game n)

/-- Average the pointwise estimate. The expected correction never costs
anything, including for an item that surely overflows. -/
theorem average (i : Fin n) (z r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (v : ℝ → ℝ) (hv : Integrable v (G.law i))
    (hd : ∀ s, 0 ≤ s → v s ≤ if s ≤ r then F (z + G.price i) (r-s) else 0) :
    (∫ s, v s ∂G.law i) ≤ F z r := by
  let a := G.price i
  let c := slope (z+a) r
  let u := fun s : ℝ => a * (if s ≤ 1 then (1:ℝ) else 0)
  have hu : Integrable u (G.law i) := (G.intTest i).const_mul a
  have hdiff : Integrable (fun s => u s - min s 1) (G.law i) := hu.sub (G.intSize i)
  calc
    _ ≤ ∫ s, F z r + c * (u s - min s 1) ∂G.law i := by
      apply integral_mono_ae hv ((integrable_const _).add (hdiff.const_mul c))
      filter_upwards [G.size_nonneg i] with s hs
      apply (hd s hs).trans
      change _ ≤ F z r + c * (u s - min s 1)
      dsimp [u]
      rw [mul_ite, mul_one, mul_zero]
      exact oneStep hr hr1 (G.price_nn i) hs
    _ = F z r + c * (a * G.chance i - G.cost i) := by
      rw [integral_add (integrable_const _) (hdiff.const_mul c), integral_const, probReal_univ,
        one_smul, integral_const_mul, integral_sub hu (G.intSize i)]
      unfold u
      rw [integral_const_mul]
      rfl
    _ ≤ F z r := add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (slope_nonneg _ _) (sub_nonpos.mpr (G.price_le i)))

def already (A : Finset (Fin n)) : ℝ := ∑ j ∈ Aᶜ, G.price j

theorem already_erase (A : Finset (Fin n)) (i : Fin n) (hi : i ∈ A) :
    G.already (A.erase i) = G.already A + G.price i := by
  have e : (A.erase i)ᶜ = insert i Aᶜ := by
    ext j
    simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert, ne_eq, not_and_or, not_not]
  have h : i ∉ Aᶜ := by simp [hi]
  unfold already
  rw [e, Finset.sum_insert h, add_comm]

theorem retained_price {A : Finset (Fin n)} {r : ℝ} {b : Fin n → ℝ}
    (h : G.Outcome A r b) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ∑ j, G.price j * b j ≤ F (G.already A) r := by
  induction h with
  | stop A r =>
    apply le_trans _ (dominates _ _ hr)
    have e : Aᶜ = Finset.univ.filter (fun j => j ∉ A) := by
      ext j
      simp
    unfold already
    rw [e, Finset.sum_filter]
    simp only [mul_ite, mul_zero, mul_one, ite_not, le_refl]
  | take A r i hi b hb over _ ih =>
    have pint (j : Fin n) (_ : j ∈ Finset.univ) :
        Integrable (fun s => G.price j * b s j) (G.law i) :=
      (hb j).const_mul _
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum Finset.univ pint]
    apply G.average i _ _ hr hr1 _ (integrable_finsetSum _ pint)
    intro s hs
    by_cases e : s ≤ r
    · rw [ite_eq_left e, ← G.already_erase A i hi]
      exact ih s hs e (sub_nonneg.mpr e) ((sub_le_self r hs).trans hr1)
    rw [ite_eq_right e, over s (lt_of_not_ge e)]
    simp

end Risky.Game
end
