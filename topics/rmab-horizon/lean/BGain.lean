import BQuestion

/-!
A one-step drift inequality bounds every finite-horizon reward up to the
initial potential. For a fixed number of arms the potential contributes
arbitrarily little to the average reward at sufficiently long horizons.
-/

noncomputable section
namespace Bandit
open State

/-- A constant upper error survives product expectation unchanged. Only
values on configurations of the prescribed size enter the expectation. -/
lemma joint_shift_le {δ : ℝ} (hv : Valid δ) (s : Config) (a : Action)
    (ha : a.length = s.length) (f V : Config → ℝ) (C : ℝ)
    (hf : ∀ y : Config, y.length = s.length → f y ≤ C + V y) :
    joint δ s a f ≤ C + joint δ s a V := by
  induction s generalizing a f V with
  | nil => exact hf [] rfl
  | cons x xs ih =>
    cases a with
    | nil => simp at ha
    | cons b bs =>
      have hlen : bs.length = xs.length := Nat.succ.inj ha
      have term (y : State) :
          row δ x b y * joint δ xs bs (fun ys => f (y :: ys)) ≤
          row δ x b y * (C + joint δ xs bs (fun ys => V (y :: ys))) :=
        mul_le_mul_of_nonneg_left
          (ih bs hlen _ _ (fun ys hy => hf (y :: ys) (congrArg Nat.succ hy)))
          ((hv.1 x b).1 y)
      rw [joint, joint]
      refine (add_le_add (add_le_add (term A) (term B)) (term D)).trans_eq ?_
      have mass_one := (hv.1 x b).2
      simp only [step, sum3] at mass_one ⊢
      linarith only [congrArg (fun r : ℝ => r * C) mass_one]

/-- A common upper bound for the supported actions bounds their weighted
sum after multiplication by the total weight. -/
private lemma weighted_bound (l : List (Action × ℝ)) (f : Action → ℝ) (K : ℝ)
    (h : ∀ aw ∈ l, 0 ≤ aw.2 ∧ f aw.1 ≤ K) :
    (l.map fun aw => aw.2 * f aw.1).sum ≤ (l.map Prod.snd).sum * K := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hw, hx⟩ := h x List.mem_cons_self
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx hw)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem gain_bound {n : ℕ} (hn : 0 < n) {δ : ℝ} (hv : Valid δ)
    (V : Config → ℝ) (pos : ∀ s, 0 ≤ V s)
    (drift : ∀ (s : Config) (a : Action), s.length = n → a.length = n →
      pulls a ≤ (n : ℝ)/2 → live s + joint δ s a V ≤ 9/16 * n + V s)
    (π : Schedule) (hp : ∀ i, feasible n (π i)) (s : Config) (hs : s.length = n)
    : (∃ C : ℝ, ∀ t : ℕ, total δ π t 0 s ≤ 9/16 * t * s.length + C) ∧
      ∀ g, Gain δ π s g → g ≤ 9/16 := by
  have finite_bound (t i : ℕ) (x : Config) (hx : x.length = n) :
      total δ π t i x ≤ 9/16 * t * n + V x := by
    induction t generalizing i x with
    | zero => simpa [total] using pos x
    | succ t ih =>
      obtain ⟨mass_one, support⟩ := hp i x hx
      have mix := weighted_bound (π i x) (fun a => joint δ x a (total δ π t (i+1)))
        (9/16 * (t : ℝ) * n + 9/16 * n + V x - live x) (by
          intro aw haw
          obtain ⟨hw, ha, hb⟩ := support aw haw
          refine ⟨hw, ?_⟩
          have shift := joint_shift_le hv x aw.1 (ha.trans hx.symm) (total δ π t (i+1)) V
            (9/16 * t * n) (fun y hy => ih (i+1) y (hy.trans hx))
          linarith only [shift, drift x aw.1 hx ha hb])
      rw [mass_one, one_mul] at mix
      rw [total, Nat.cast_succ]
      linarith only [mix]
  refine ⟨⟨V s, fun t => ?_⟩, ?_⟩
  · rw [hs]
    exact finite_bound t 0 s hs
  intro g hg
  -- Half of a putative excess controls the limit error. The other half
  -- eventually dominates the initial potential.
  by_contra! h
  let ε := (g - 9/16) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr h)
  have hen : 0 < ε * n := mul_pos he (Nat.cast_pos.mpr hn)
  obtain ⟨T, hT⟩ := hg ε he
  obtain ⟨M, hM⟩ := exists_nat_gt (V s / (ε * n))
  let t := T + M + 1
  have ht : T ≤ t := Nat.le_succ_of_le (Nat.le_add_right T M)
  have hm : M ≤ t := Nat.le_succ_of_le (Nat.le_add_left M T)
  have small : V s < t * (ε * n) :=
    (div_lt_iff₀ hen).mp (hM.trans_le (Nat.cast_le.mpr hm))
  have lower := (abs_le.mp (hT t ht (Nat.succ_pos _))).1
  rw [hs] at lower
  dsimp only [ε] at lower small
  linarith only [lower, small, finite_bound t 0 s hs]

end Bandit
