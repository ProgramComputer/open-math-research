import IndependentRegular
import Counting

/-!
Reduction of the independently formulated open-loop problem to Mixing.Claim.
No estimate about optimal words is assumed beyond that claim.
-/
noncomputable section
namespace IndependentRegular

def pack (P : Kernel) (r : Rewards) : Mixing.System :=
  fun a => ⟨P a true true, P a false true, r a true, r a false⟩

lemma pack_good (P : Kernel) (r : Rewards) (h : Stochastic P)
    (hc : Contracting P) (a : Bool) : (pack P r a).good := by
  have hupper (i : Bool) : P a i true ≤ 1 := by
    linarith [h.1 a i false, h.2 a i]
  exact ⟨h.1 a true true, hupper true, h.1 a false true, hupper false, hc a⟩

lemma pack_law (P : Kernel) (r : Rewards) (w : Schedule) (p : ℝ) (k : ℕ) :
    Mixing.law (pack P r) w p k = law P w p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Mixing.law, law, ih]
    rfl

lemma pack_total (P : Kernel) (r : Rewards) (w : Schedule) (p : ℝ) (n : ℕ) :
    Mixing.total (pack P r) w p n = total P r w p n := by
  unfold Mixing.total total
  apply Finset.sum_congr rfl
  intro k _
  rw [pack_law]
  rfl

lemma floor_comparison {x : ℝ} (hx : 0 ≤ x) :
    ⌊x⌋ = (⌊x⌋₊ : ℤ) := by
  apply Int.floor_eq_iff.mpr
  push_cast
  exact ⟨Nat.floor_le hx, Nat.lt_floor_add_one _⟩

lemma mech_zero_phase {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    ZeroPhase (Mixing.mech θ) θ := by
  intro k
  have h0 : 0 ≤ (k : ℝ) * θ := by positivity
  have h1 : 0 ≤ ((k : ℝ) + 1) * θ := by positivity
  have hlo : ⌊(k : ℝ) * θ⌋₊ ≤ ⌊((k : ℝ) + 1) * θ⌋₊ := by
    apply Nat.floor_mono
    linarith
  have hhi : ⌊((k : ℝ) + 1) * θ⌋₊ < ⌊(k : ℝ) * θ⌋₊ + 2 := by
    have ht : (⌊((k : ℝ) + 1) * θ⌋₊ : ℝ) < (⌊(k : ℝ) * θ⌋₊ : ℝ) + 2 := by
      linarith [Nat.floor_le h1, Nat.lt_floor_add_one ((k : ℝ) * θ)]
    exact_mod_cast ht
  rw [floor_comparison h1, floor_comparison h0]
  simp only [Mixing.mech, decide_eq_true_eq]
  split <;> omega

lemma count_as_sum (w : Schedule) (i m : ℕ) :
    (∑ k ∈ Finset.range m, if w (i + k) then (1 : ℝ) else 0) =
      (Mixing.count w i m : ℝ) := by
  induction m with
  | zero => simp [Mixing.count]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Mixing.cnt_succ]
    rfl

lemma mech_regular {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    Regular (Mixing.mech θ) θ := by
  intro i m
  rw [count_as_sum]
  exact Mixing.mech_counts hθ hθ' i m

/-- The same θ gives the discrepancy and the zero-phase rule. -/
theorem asSpecified (h : Mixing.Claim) : Claim := by
  intro P r hP hC
  obtain ⟨w, g, _, ⟨θ, hθ, hθ', hw⟩, hb⟩ := h (pack P r) (pack_good P r hP hC)
  subst w
  refine ⟨Mixing.mech θ, θ, g, hθ, hθ', mech_zero_phase hθ hθ', mech_regular hθ hθ', ?_⟩
  simpa only [pack_total] using hb

end IndependentRegular
end
