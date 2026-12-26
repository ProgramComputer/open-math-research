import BlockRate
import MaxContinuity

/-! Attainment and continuity with fixed coefficient support. -/
noncomputable section
namespace CellAverage

variable {n : ℕ} {q : Poly} {u a : ℝ} {v : ℕ → ℝ}

theorem TendsPoly.block {P : ℕ → Poly} (h : TendsPoly P q) (b : ∀ i, Block n (P i)) :
    Block n q := fun i j e => (h _).eq_zero (fun k => b k i j e)

theorem block_of_zero (lo : 0 < u) (hi : u ≤ 1) (d : Degree n q) (bq : Block n q)
    (ne : q ≠ 0) (z : residual u (blockRate n u) (square q) = 0) : BlockRoot n u q := by
  have b := zero_boundary_positive lo hi d ne z
  have psd := blockRate_psd (n:=n) lo hi
  exact ⟨d,bq,ne,(div_eq_iff b.ne').mpr (sub_eq_zero.mp z),psd,bq.annihilate d psd z⟩

theorem BlockRoot.zero (h : BlockRoot n u q) :
    residual u (blockRate n u) (square q) = 0 := h.annQ q h.degree

theorem block_exists (n : ℕ) (lo : 0 < u) (hi : u ≤ 1) : ∃ q, BlockRoot n u q := by
  obtain ⟨c,hc,con⟩ := near_inf (block_nonempty n lo hi) (block_bdd n lo hi)
  choose A hA b z using fun i => unit_from_block (hc i)
  obtain ⟨σ,hσ,q,d,ne,h⟩ := unit_compact hA
  exact ⟨q,block_of_zero lo hi d (h.block (fun i => b (σ i))) ne
    (near_square_zero (Near.const u) (con.comp hσ) d (fun _ => build_degree _ _) h
      (fun i => z (σ i)))⟩

theorem blockRate_positive (n : ℕ) (lo : 0 < u) (hi : u ≤ 1) : 0 < blockRate n u := by
  obtain ⟨p,b⟩ := block_exists n lo hi
  exact b.attained ▸ div_pos (b.degree.area_strict b.nonzero)
    (zero_boundary_positive lo hi b.degree b.nonzero b.zero)

theorem block_rate_characterized (lo : 0 < u) (hi : u ≤ 1)
    (d : Degree n q) (bq : Block n q) (ne : q ≠ 0) (z : residual u a (square q) = 0)
    (psd : ∀ p, Degree n p → Block n p → 0 ≤ residual u a (square p)) :
    a = blockRate n u := by
  have b := zero_boundary_positive lo hi d ne z
  apply le_antisymm
  · apply le_csInf (block_nonempty n lo hi)
    rintro _ ⟨_,⟨p,dp,bp,rfl⟩,np,rfl⟩
    exact (le_div_iff₀ ((dp.trace_lower lo hi).lt_of_ne np.symm)).mpr
      (sub_nonneg.mp (psd p dp bp))
  · rw [← (div_eq_iff b.ne').mpr (sub_eq_zero.mp z)]
    exact csInf_le (block_bdd n lo hi) ⟨_,⟨q,d,bq,rfl⟩,b.ne',rfl⟩

theorem block_rate_limit (lo : 0 < u) (hi : u ≤ 1) (hv : interiorSeq v) (lim : Near v u)
    (ha : Near (fun i => blockRate n (v i)) a) : a = blockRate n u := by
  have approx (i : ℕ) : blockRate n (v i) ∈ ratios (v i) (blockSquares n) := by
    obtain ⟨p,h⟩ := block_exists n (hv i).1 (hv i).2
    have b := zero_boundary_positive (hv i).1 (hv i).2 h.degree h.nonzero h.zero
    exact ⟨_,⟨p,h.degree,h.block,rfl⟩,b.ne',h.attained.symm⟩
  choose A hA b z using fun i => unit_from_block (approx i)
  obtain ⟨σ,hσ,q,d,ne,h⟩ := unit_compact hA
  have eq := near_square_zero (lim.comp hσ) (ha.comp hσ) d
    (fun _ => build_degree _ _) h (fun i => z (σ i))
  apply block_rate_characterized lo hi d (h.block (fun i => b _)) ne eq
  intro p dp bp
  have hp : TendsPoly (fun _ => square p) (square p) := fun w => Near.const _
  exact (hp.cost lim ha).nonneg (fun i => blockRate_psd (hv i).1 (hv i).2 p dp bp)

theorem blockRate_along (n : ℕ) : Along (blockRate n) := by
  intro u lo hi v hv lim
  apply near_of_selections
  intro σ hσ
  let A : ℕ → Table := fun i _ _ => blockRate n (v (σ i))
  have b (i j k : ℕ) (_ : j ≤ 0) (_ : k ≤ 0) : |A i j k| ≤ 1 := by
    obtain ⟨l,r⟩ := hv (σ i)
    unfold A
    rw [abs_of_nonneg (blockRate_lower n l r)]
    exact (blockRate_upper n l r).trans (by norm_num)
  obtain ⟨τ,B,hτ,hB⟩ := table_compact A 0 b
  have ha : Near (fun i => blockRate n (v (σ (τ i)))) (B 0 0) := hB 0 0 le_rfl le_rfl
  have e := block_rate_limit lo hi (fun i => hv _) ((lim.comp hσ).comp hτ) ha
  exact ⟨τ,e ▸ ha⟩

theorem via_block_max : BlockMaxTest :=
  fun n => ⟨blockRate_along n,fun _ lo hi =>
    ⟨blockRate_positive n lo hi,blockRate_upper n lo hi,block_exists n lo hi⟩⟩

end CellAverage
