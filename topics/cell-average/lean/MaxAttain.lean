import MaxCompact
import MaxVariation
import Connected

/-!
Approach the infimum by square quotients. Each gives a zero of its
own residual. Pass to a nonzero coefficient limit before dividing by
the boundary value. Strict area positivity forces that value to be
positive at the limit.
-/
noncomputable section
namespace CellAverage

variable {n : ℕ} {q : Poly} {u a : ℝ}

theorem zero_boundary_positive (lo : 0 < u) (hi : u ≤ 1)
    (d : Degree n q) (ne : q ≠ 0) (z : residual u a (square q) = 0) :
    0 < boundary u (square q) := by
  apply (d.trace_lower lo hi).lt_of_ne
  intro e
  rw [residual,← e,mul_zero,sub_zero] at z
  exact (d.area_strict ne).ne' z

theorem best_of_zero (lo : 0 < u) (hi : u ≤ 1) (d : Degree n q) (ne : q ≠ 0)
    (z : residual u (squareRate n u) (square q) = 0) : BestRoot n u q := by
  have b := zero_boundary_positive lo hi d ne z
  have h := sub_eq_zero.mp z
  have psd := squareRate_psd (n:=n) lo hi
  refine ⟨d,ne,d.area_strict ne,b,(div_eq_iff b.ne').mpr h,?_,psd,d.annihilate psd z⟩
  intro p dp np
  rw [div_le_div_iff₀ (dp.area_strict np) (d.area_strict ne),h]
  calc
    _ = boundary u (square q) * (squareRate n u * boundary u (square p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_nonneg.mp (psd p dp)) b.le

theorem BestRoot.zero (h : BestRoot n u q) :
    residual u (squareRate n u) (square q) = 0 := h.annQ q h.degree

theorem BestRoot.rate_pos (h : BestRoot n u q) : 0 < squareRate n u :=
  h.attained ▸ div_pos h.areaPositive h.boundaryPositive

theorem rate_characterized (lo : 0 < u) (hi : u ≤ 1)
    (d : Degree n q) (ne : q ≠ 0) (z : residual u a (square q) = 0)
    (psd : ∀ p, Degree n p → 0 ≤ residual u a (square p)) : a = squareRate n u := by
  have b := zero_boundary_positive lo hi d ne z
  apply le_antisymm
  · apply le_csInf ⟨_,rate_trial n u⟩
    rintro _ ⟨_,⟨p,dp,rfl⟩,np,rfl⟩
    have d' : Degree n p := dp.mono (by omega)
    exact (le_div_iff₀ ((d'.trace_lower lo hi).lt_of_ne np.symm)).mpr
      (sub_nonneg.mp (psd p d'))
  · rw [← (div_eq_iff b.ne').mpr (sub_eq_zero.mp z)]
    exact csInf_le (rate_bdd n lo hi) ⟨_,⟨q,d.half_twice,rfl⟩,b.ne',rfl⟩

theorem near_square_zero {v c : ℕ → ℝ} {P : ℕ → Poly}
    (hv : Near v u) (hc : Near c a) (d : Degree n q) (dp : ∀ i, Degree n (P i))
    (h : TendsPoly P q) (z : ∀ i, residual (v i) (c i) (square (P i)) = 0) :
    residual u a (square q) = 0 :=
  ((h.prod d dp h).cost hv hc).eq_zero z

theorem best_exists (n : ℕ) (lo : 0 < u) (hi : u ≤ 1) : ∃ q, BestRoot n u q := by
  obtain ⟨c,hc,con⟩ := near_inf ⟨_,rate_trial n u⟩ (rate_bdd n lo hi)
  choose A hA z using fun i => unit_from_ratio (hc i)
  obtain ⟨σ,hσ,q,d,ne,h⟩ := unit_compact hA
  exact ⟨q,best_of_zero lo hi d ne
    (near_square_zero (Near.const u) (con.comp hσ) d (fun _ => build_degree _ _) h
      (fun i => z (σ i)))⟩

end CellAverage
