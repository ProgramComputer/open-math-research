import Support

/-! The span rule keeps the last coordinate fixed until after the Nth query. -/
noncomputable section
namespace Inexact
variable {d N : ℕ} {e : Fin (N+1) ↪ Fin d} {g : E d → E d} {x₀ : E d}

lemma follows_tail (hs : ∀ x n, Tail e (x-x₀) n → Tail e (g x) (n+1))
    {x : ℕ → E d} (hf : Follows N x₀ g x) (n : ℕ) (hn : n ≤ N) :
    Tail e (x n - x₀) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · subst n
      intro i _
      rw [hf.1, sub_self]
      rfl
    have hm := hf.2 n (Nat.pos_of_ne_zero h) hn
    refine Submodule.span_induction (p := fun z _ => Tail e z n) ?_ ?_ ?_ ?_ hm
    · rintro z ⟨j,hj,rfl⟩ i hi
      exact hs (x j) j (ih j hj (hj.le.trans hn)) i (Nat.succ_le_of_lt (hj.trans_le hi))
    · exact fun _ _ => rfl
    · intro u v _ _ hu hv i hi
      simp only [PiLp.add_apply, hu i hi, hv i hi, add_zero]
    · intro c u _ hu i hi
      simp only [PiLp.smul_apply, hu i hi, smul_zero]

lemma last_cost (a b t : ℕ → ℝ) {x : E d} (hx : Tail e (x-x₀) N) :
    b N - t N/2 ≤ value e a b t x₀ x := by
  let k := Fin.last N
  let u : Fin (N+1) → ℝ := fun i => if i = k then 1 else 0
  have hu : u ∈ simplex N := by
    constructor
    · intro i
      unfold u
      split <;> norm_num
    · simp [u]
  have he : phi e a b t x₀ x u = b N - t N/2 := by
    unfold phi
    rw [Finset.sum_eq_single k]
    · simp [u, hx k le_rfl, k]
    · intro i _ hi
      simp [u,hi]
    · simp
  exact he.ge.trans (phi_le_value hu)

end Inexact
