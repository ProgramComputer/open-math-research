import CubicMoment

namespace CubicConstant

/-- For a prefix of length between ten and the square root of the field size,
the proportion of nonzero multipliers with at most half the baseline count is at most
(28.8/X). -/
theorem half_count {p X : ℕ} [Fact p.Prime]
    (h₁₀ : 10 ≤ X) (hX : X ≤ p.sqrt) {b₀ : ZMod p} (hb₀ : b₀ ≠ 0) :
    5 * (X : ℤ) * ↑(((Finset.univ.erase 0 : Finset (ZMod p)).filter
      (fun u => 2 * (CubicMoment.points p X (b₀ * u ^ 6) : ℤ) ≤ X)).card) ≤
      144 * ((p : ℤ) - 1) := by
  have hp : 3 < p := by
    have := (h₁₀.trans hX).trans (Nat.sqrt_le_self p)
    omega
  let D : ℕ := (X + 1) / 2
  let S : Finset (ZMod p) := Finset.univ.erase 0
  let B := S.filter (fun u => 2 * (CubicMoment.points p X (b₀ * u ^ 6) : ℤ) ≤ X)
  let T := S.filter (fun u => (D : ℤ)^2 ≤ ((CubicMoment.points p X (b₀*u^6) : ℤ)-X)^2)
  let N : ℤ := B.card
  have hXD : (X : ℤ) ≤ 2 * (D : ℤ) := by dsimp [D]; omega
  have hDX : 2 * (D : ℤ) ≤ (X : ℤ) + 1 := by dsimp [D]; omega
  have hsubset : B ⊆ T := by
    intro u hu
    obtain ⟨hu, hc⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hu, ?_⟩
    have hgap : (D : ℤ) ≤ (X : ℤ) - (CubicMoment.points p X (b₀*u^6) : ℤ) := by omega
    nlinarith [mul_nonneg
      (sub_nonneg.mpr hgap)
      (show 0 ≤ (X : ℤ) - (CubicMoment.points p X (b₀*u^6) : ℤ) + D by omega)]
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hcast : N ≤ (T.card : ℤ) := by
    dsimp only [N]
    exact_mod_cast Finset.card_le_card hsubset
  have hcut := CubicMoment.orbit_tail hp hX D hb₀
  change (D : ℤ)^2 * (T.card : ℤ) ≤ _ at hcut
  have hc : (CubicMoment.correction p X : ℤ) ≤ 2 := by
    unfold CubicMoment.correction
    split <;> norm_num
  have hs : (X : ℤ)^2 ≤ 4 * (D : ℤ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hXD)
      (show 0 ≤ 2 * (D : ℤ) + X by positivity)]
  have hprod : (X : ℤ)^2 * N ≤ 4 * ((D : ℤ)^2 * (T.card : ℤ)) := by
    calc
      _ ≤ (4 * (D : ℤ)^2) * N := mul_le_mul_of_nonneg_right hs hN
      _ ≤ (4 * (D : ℤ)^2) * (T.card : ℤ) := mul_le_mul_of_nonneg_left hcast (by positivity)
      _ = _ := by ring
  have htail : (X : ℤ)^2 * N ≤ 24 * ((p : ℤ) * ((X : ℤ) + 2) - (X : ℤ)^2) := by
    have hcorr := mul_le_mul_of_nonneg_left
      (add_le_add_left hc (X : ℤ)) (show 0 ≤ (p : ℤ) by positivity)
    nlinarith [sq_nonneg (CubicMoment.charSum p X)]
  have h₁₀Z : (10 : ℤ) ≤ (X : ℤ) := by exact_mod_cast h₁₀
  have hbound : 5 * ((X : ℤ)^2 * N) ≤ (X : ℤ) * (144 * ((p : ℤ) - 1)) := by
    have hscale := mul_nonneg (show 0 ≤ (X : ℤ) - 10 by omega)
      (show 0 ≤ (p : ℤ) by positivity)
    have hdrop := mul_nonneg (show 0 ≤ 5 * (X : ℤ) - 6 by omega)
      (show 0 ≤ (X : ℤ) by positivity)
    nlinarith
  change 5 * (X : ℤ) * N ≤ _
  apply le_of_mul_le_mul_left (a := (X : ℤ)) _ (by omega)
  nlinarith only [hbound]

end CubicConstant
