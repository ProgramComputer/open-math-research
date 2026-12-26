import MaxAttain

/-!
For varying parameters, pass both nonnegativity on fixed squares and
vanishing on a varying normalized square to the limit. Together they
characterize the limiting rate. The limiting root need not be unique.
-/
noncomputable section
namespace CellAverage

variable {n : ℕ} {u a : ℝ} {v c : ℕ → ℝ}

theorem near_of_selections
    (h : ∀ σ : ℕ → ℕ, (∀ i, i ≤ σ i) → ∃ τ : ℕ → ℕ, Near (fun i => v (σ (τ i))) u) :
    Near v u := by
  intro ε he
  by_contra! bad
  choose σ hσ miss using bad
  obtain ⟨τ,lim⟩ := h σ hσ
  obtain ⟨N,hN⟩ := lim ε he
  exact (hN N le_rfl).not_ge (miss (τ N))

theorem rate_subsequence (n : ℕ) (hv : interiorSeq v) :
    ∃ (σ : ℕ → ℕ) (a : ℝ), (∀ i, i ≤ σ i) ∧ Near (fun i => squareRate n (v (σ i))) a := by
  let A : ℕ → Table := fun i _ _ => squareRate n (v i)
  have b (i j k : ℕ) (_ : j ≤ 0) (_ : k ≤ 0) : |A i j k| ≤ 1 := by
    obtain ⟨lo,hi⟩ := hv i
    unfold A
    rw [abs_of_nonneg (squareRate_lower n lo hi)]
    exact (squareRate_upper n lo hi).trans (by norm_num)
  obtain ⟨σ,B,hσ,lim⟩ := table_compact A 0 b
  exact ⟨σ,B 0 0,hσ,lim 0 0 le_rfl le_rfl⟩

theorem rate_limit (lo : 0 < u) (hi : u ≤ 1) (hv : interiorSeq v) (lim : Near v u)
    (ha : Near (fun i => squareRate n (v i)) a) : a = squareRate n u := by
  have approx (i : ℕ) : squareRate n (v i) ∈ ratios (v i) (squares (2*n)) := by
    obtain ⟨p,h⟩ := best_exists n (hv i).1 (hv i).2
    exact ⟨_,⟨p,h.degree.half_twice,rfl⟩,h.boundaryPositive.ne',h.attained.symm⟩
  choose A hA z using fun i => unit_from_ratio (approx i)
  obtain ⟨σ,hσ,q,d,ne,h⟩ := unit_compact hA
  have eq := near_square_zero (lim.comp hσ) (ha.comp hσ) d
    (fun _ => build_degree _ _) h (fun i => z (σ i))
  apply rate_characterized lo hi d ne eq
  intro p dp
  have hp : TendsPoly (fun _ => square p) (square p) := fun w => Near.const _
  exact (hp.cost lim ha).nonneg (fun i => squareRate_psd (hv i).1 (hv i).2 p dp)

theorem squareRate_along (n : ℕ) : Along (squareRate n) := by
  intro u lo hi v hv lim
  apply near_of_selections
  intro σ hσ
  obtain ⟨τ,a,hτ,ha⟩ := rate_subsequence n (v:=fun i => v (σ i)) (fun i => hv _)
  have e := rate_limit lo hi (fun i => hv _) ((lim.comp hσ).comp hτ) ha
  exact ⟨τ,e ▸ ha⟩

theorem via_square_max : SquareMaxTest := by
  intro n
  refine ⟨squareRate_along n,fun u lo hi => ?_⟩
  obtain ⟨q,h⟩ := best_exists n lo hi
  exact ⟨h.rate_pos,squareRate_upper n lo hi,q,h⟩

end CellAverage
