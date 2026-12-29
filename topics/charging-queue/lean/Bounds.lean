import EVClaim
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Finite-horizon inequalities imply bounds on the limsup objectives. -/
noncomputable section
namespace EV
variable {g : Bool} {P : Policy g} {f : Fee}

lemma eventually_small (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C ≤ (n : ℝ) * ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (C / ε)
  exact ⟨N,fun n hn => (div_le_iff₀ he).mp (hN.le.trans (by exact_mod_cast hn))⟩

lemma cap_of_bound {C d : ℝ} (h : ∀ n, amount P f n ≤ (n : ℝ) * d + C) :
    cap P f d := by
  intro ε he
  obtain ⟨N,hN⟩ := eventually_small C he
  refine ⟨N,fun n hn => ?_⟩
  rw [mul_add]
  exact (h n).trans (add_le_add_right (hN n hn) _)

lemma no_smaller {d e C : ℝ} (he : cap P queue e)
    (h : ∀ n : ℕ, (n : ℝ) * d - C ≤ amount P queue n) : d ≤ e := by
  by_contra! hlt
  have hp : 0 < (d-e)/2 := by linarith
  obtain ⟨N,hN⟩ := he _ hp
  obtain ⟨M,hM⟩ := eventually_small (C+1) hp
  let n := max M N
  linarith only [hN n (le_max_right _ _),hM n (le_max_left _ _),h n]

lemma joint_lower {e C : ℝ} (hb : cap P grid (7/8)) (he : cap P queue e)
    (h : ∀ n : ℕ, (n : ℝ) * 2 - C ≤ amount P queue n + amount P grid n) : 9/8 ≤ e := by
  by_contra! hlt
  have hp : 0 < (9/8-e)/3 := by linarith
  obtain ⟨N,hN⟩ := he _ hp
  obtain ⟨M,hM⟩ := hb _ hp
  obtain ⟨K,hK⟩ := eventually_small (C+1) hp
  let n := max K (max M N)
  have kn : K ≤ n := le_max_left _ _
  have mn : M ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have nn : N ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  linarith only [hN n nn,hM n mn,hK n kn,h n]

def Good (s : State) := 1 ≤ s.q ∧ s.b ≤ 1

lemma step_good (s : State) (r : ℕ) (a : Move) : Good (step s r a) := by
  exact ⟨Nat.le_add_left 1 _,min_le_left _ _⟩

lemma mean_lower {s : State} (D : Law g s) (F : Move → ℝ) (c : ℝ)
    (h : ∀ a, legal g s a → c ≤ F a) :
    c ≤ ∑ a ∈ D.support, D.weight a * F a := by
  calc
    c = ∑ a ∈ D.support, D.weight a * c := by rw [← Finset.sum_mul,D.mass,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (h a (D.valid a ha)) (D.pos a ha)

lemma queue_min (P : Policy g) (n : ℕ) (l : History) (s : State) (hs : Good s) :
    (n : ℝ) ≤ future P queue n l s := by
  induction n generalizing l s with
  | zero => simp [future]
  | succ n ih =>
    have one (r p : ℕ) :
        1 + (n : ℝ) ≤ period P queue (future P queue n) l s r p := by
      unfold period
      apply mean_lower
      intro a _
      exact add_le_add (by exact_mod_cast hs.1 : (1 : ℝ) ≤ s.q)
        (ih _ _ (step_good s r a))
    rw [future,Nat.cast_succ]
    dsimp only
    linarith only [one 0 1,one 0 3,one 1 1,one 1 3]

lemma queue_bound (P : Policy g) (n : ℕ) :
    (n : ℝ) * 1 - 0 ≤ amount P queue n := by
  cases n with
  | zero => simp [amount]
  | succ n =>
    rw [amount, Nat.cast_succ, mul_one, sub_zero, add_comm]
    unfold period
    apply mean_lower
    intro a _
    simpa only [queue, Nat.cast_one] using
      add_le_add_right (queue_min P n ((⟨1,0⟩,0,1,a)::[]) _ (step_good ⟨1,0⟩ 0 a)) (1 : ℝ)

end EV
