import BQuestion

/-!
The two-step overlap of the three-state arm and its stationary relaxation.
Both actions redistribute the surviving mass evenly over the two live states.
A fixed second action can protect only half that mass. State feedback can
protect all of it in the relaxation at a mean cost of one half per arm.
-/

noncomputable section
namespace Bandit
open State

private lemma reset_range (δ : ℝ) (h : 0 < δ) (u : δ ≤ 1/2)
    (s : State) (a : Bool) : 0 ≤ reset δ s a ∧ reset δ s a ≤ 1 := by
  cases s <;> cases a <;> norm_num [reset]
  constructor <;> linarith

private lemma valid_arm (δ : ℝ) (h : 0 < δ) (u : δ ≤ 1/2) : Valid δ := by
  constructor
  · intro s a
    obtain ⟨lo, hi⟩ := reset_range δ h u s a
    constructor
    · intro y
      cases y <;> simp only [row] <;> linarith
    · simp only [sum3, row]
      ring
  · intro s y
    have hd : 0 < δ * (1 - δ) := mul_pos h (by linarith)
    cases s <;> cases y <;> norm_num [two, step, sum3, row, reset] <;>
      linarith [sq_nonneg (1 - δ)]

private lemma two_nonneg (δ : ℝ) (v : Valid δ) (s : State) (a b : Bool)
    (y : State) : 0 ≤ two δ s a b y := by
  have term (z : State) : 0 ≤ row δ s a z * row δ z b y :=
    mul_nonneg ((v.1 s a).1 z) ((v.1 z b).1 y)
  exact add_nonneg (add_nonneg (term A) (term B)) (term D)

/-- At most half of the live mass survives a prescribed second action.
At most half of the mass in D recovers. -/
private lemma two_dead (δ : ℝ) (h : 0 < δ) (u : δ ≤ 1/2)
    (s : State) (a b : Bool) : 1/2 ≤ two δ s a b D := by
  have hr := (reset_range δ h u s a).2
  have hc := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr u)
  simp only [reset] at hr hc
  cases b <;> simp only [two, step, sum3, row, reset] <;> linarith

private lemma mixing_arm (δ : ℝ) (h : 0 < δ) (u : δ ≤ 1/2) (v : Valid δ) :
    Mixing δ := by
  constructor
  · intro s t a b
    have entry (y : State) : 0 ≤ min (two δ s a b y) (two δ t false false y) :=
      le_min (two_nonneg δ v s a b y) (two_nonneg δ v t false false y)
    exact le_add_of_nonneg_of_le (add_nonneg (entry A) (entry B))
      (le_min (two_dead δ h u s a b) (two_dead δ h u t false false))
  · refine ⟨D, A, true, true, ?_⟩
    norm_num [overlap, two, step, sum3, row, reset, min_def]

private def safeOcc : Occ
  | A, false | B, true => 1/2
  | _, _ => 0

private lemma safe_feasible (δ : ℝ) :
    normalized safeOcc ∧ stationary δ safeOcc := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s a
    cases s <;> cases a <;> norm_num [safeOcc]
  · norm_num [sum3, mass, safeOcc]
  · intro y
    cases y <;> norm_num [mass, sum3, safeOcc, row, reset]

private lemma payoff_bound (x : Occ) (hx : normalized x) : payoff x ≤ 1 := by
  have hd : 0 ≤ mass x D := add_nonneg (hx.1 D false) (hx.1 D true)
  have hm := hx.2
  simp only [payoff, sum3, reward] at *
  linarith

private lemma lp_arm (δ : ℝ) (n : ℕ) : LP δ n := by
  constructor
  · refine ⟨List.replicate n safeOcc, List.length_replicate, ?_, ?_, ?_⟩
    · intro x hx
      obtain rfl := (List.mem_replicate.mp hx).2
      exact safe_feasible δ
    · have ha : active safeOcc = 1/2 := by norm_num [active, sum3, safeOcc]
      simp [List.map_replicate, ha, List.sum_replicate, div_eq_mul_inv]
    · have hp : payoff safeOcc = 1 := by norm_num [payoff, mass, sum3, safeOcc, reward]
      simp [List.map_replicate, hp, List.sum_replicate]
  · intro xs hn hx
    subst n
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have h1 := payoff_bound x (hx x (by simp))
      have h2 := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

theorem arm (δ : ℝ) (n : ℕ) (h : 0 < δ) (u : δ ≤ 1/2) :
    Valid δ ∧ Mixing δ ∧ LP δ n := by
  have v := valid_arm δ h u
  exact ⟨v, mixing_arm δ h u v, lp_arm δ n⟩

end Bandit
