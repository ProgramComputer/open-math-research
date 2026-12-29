import Sequence
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-! A bounded solution of the stopped first-step equation.
The finite approximations count slots through the first trigger, up to a horizon.
A prescribed block of outcomes bounds them uniformly over all legal states. -/

noncomputable section
namespace Channels
open Classical Filter
open scoped Topology

namespace ReturnTime

variable {x : State} {n : ℕ} {B : ℝ}

/-- The next success ends the wait precisely when the next ranking is beta. -/
def truncated : ℕ → State → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x =>
      1 + chance x * (if ranked x = beta then 0 else truncated n (ranked x)) +
        (1 - chance x) * truncated n (failure x)

theorem one (x : State) : truncated 1 x = 1 := by
  simp [truncated]

theorem step_le (hx : Legal x) {s f : ℝ}
    (hs : (if ranked x = beta then 0 else truncated n (ranked x)) ≤ s)
    (hf : truncated n (failure x) ≤ f) :
    truncated (n+1) x ≤ 1 + chance x * s + (1 - chance x) * f := by
  rw [truncated]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hx.prob.1.le))
    (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hx.prob.2.le))

theorem increasing (hx : Legal x) : Monotone (fun n => truncated n x) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing x with
  | zero =>
    change truncated 0 x ≤ truncated 1 x
    rw [one, truncated]
    exact zero_le_one
  | succ k ih =>
    change truncated (k+1) x ≤ truncated ((k+1)+1) x
    conv_rhs => rw [truncated]
    refine step_le hx ?_ (ih hx.fail)
    split
    · exact le_rfl
    · exact ih hx.rank

/-- An upper bound on the ordinary success branch still applies if a trigger
stops the process earlier, since the truncated times are nonnegative. -/
theorem stopped_le (hx : Legal x) (hu : truncated n (ranked x) ≤ B) :
    (if ranked x = beta then 0 else truncated n (ranked x)) ≤ B := by
  split
  · have h : truncated 0 (ranked x) ≤ truncated n (ranked x) :=
      increasing hx.rank (Nat.zero_le n)
    exact h.trans hu
  · exact hu

def Bound (n : ℕ) (B : ℝ) := ∀ y, Legal y → truncated n y ≤ B

theorem extra_slot (h : Bound n B) : Bound (n+1) (B+1) := by
  intro y hy
  calc
    _ ≤ 1 + chance y * B + (1 - chance y) * B :=
      step_le hy (stopped_le hy (h _ hy.rank)) (h _ hy.fail)
    _ = B+1 := by ring

theorem extra_slots (h : Bound n B) (k : ℕ) : Bound (n+k) (B+k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc B]
    exact extra_slot ih

/-- If an upper bound improves by D after failure followed by success, it
improves by at least the probability of those two outcomes times D now. -/
theorem prefix_pair (hx : Legal x) (h : Bound n B) {D : ℝ} (hd : 0 ≤ D)
    (hu : truncated n (pair x) ≤ B-D) :
    truncated (n+2) x ≤ B+2 - (1/4 * (3/4000)) * D := by
  have h₁ : truncated (n+1) (failure x) ≤ B+1 - (3/4000) * D := by
    calc
      _ ≤ 1 + chance (failure x) * (B-D) + (1 - chance (failure x)) * B :=
        step_le hx.fail (stopped_le hx.fail hu) (h _ hx.fail.fail)
      _ = B+1 - chance (failure x) * D := by ring
      _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_right hx.fail.lo hd) _
  have hf : 1/4 ≤ 1 - chance x := by linarith only [hx.hi]
  calc
    _ ≤ 1 + chance x * (B+1) + (1 - chance x) * (B+1 - (3/4000)*D) :=
      step_le hx (stopped_le hx (extra_slot h _ hx.rank)) h₁
    _ = B+2 - ((1 - chance x) * (3/4000)) * D := by ring
    _ ≤ _ := sub_le_sub_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (by norm_num)) hd) _

def pairs : ℕ → State → State
  | 0 => fun y => y
  | k+1 => fun y => pairs k (pair y)

/-- The block consists of k pairs followed by one success. The last success
saves the entire continuation bound B. Each prefix pair discounts that saving. -/
theorem block (h : Bound n B) (hb : 0 ≤ B) (k : ℕ) (hx : Legal x)
    (hend : ranked (pairs k x) = beta) :
    truncated (n + (2*k+1)) x ≤
      B + ↑(2*k+1 : ℕ) - (1/4 * (3/4000))^k * (3/4000 * B) := by
  induction k generalizing x with
  | zero =>
    change ranked x = beta at hend
    simp only [Nat.mul_zero, Nat.zero_add, Nat.cast_one, pow_zero, one_mul]
    calc
      _ ≤ 1 + chance x * 0 + (1 - chance x) * B :=
        step_le hx (by simp only [ite_eq_left hend, le_refl]) (h _ hx.fail)
      _ = B+1 - chance x * B := by ring
      _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_right hx.lo hb) _
  | succ k ih =>
    rw [Nat.mul_succ]
    calc
      _ ≤ B + ↑(2*k+1 : ℕ) + 2 - (1/4 * (3/4000)) *
          ((1/4 * (3/4000))^k * (3/4000 * B)) :=
        prefix_pair hx (extra_slots h (2*k+1)) (by positivity) (ih hx.fs hend)
      _ = _ := by rw [pow_succ]; push_cast; ring

/-- The reciprocal block probability times the block length. -/
def cap : ℝ := 15 / ((1/4 * (3/4000))^7 * (3/4000))

theorem block_bound (m : ℕ) : Bound (m*15) cap := by
  have hc : 0 ≤ cap := by unfold cap; positivity
  induction m with
  | zero =>
    intro y _
    rw [Nat.zero_mul, truncated]
    exact hc
  | succ m ih =>
    rw [Nat.succ_mul]
    intro y hy
    calc
      _ ≤ cap + ↑(2*7+1 : ℕ) - (1/4 * (3/4000))^7 * (3/4000 * cap) :=
        block ih hc 7 hy (forced y)
      _ = cap := by norm_num [cap]

theorem uniform_bound (hx : Legal x) (n : ℕ) : truncated n x ≤ cap :=
  (increasing hx (Nat.le_mul_of_pos_right n (show 0 < 15 by decide))).trans
    (block_bound n x hx)

theorem bounded (hx : Legal x) : BddAbove (Set.range (fun n => truncated n x)) := by
  refine ⟨cap, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact uniform_bound hx n

def mean (x : State) : ℝ := ⨆ n, truncated n x

theorem converges (hx : Legal x) :
    Tendsto (fun n => truncated n x) atTop (𝓝 (mean x)) :=
  tendsto_atTop_ciSup (increasing hx) (bounded hx)

theorem stopped_eq (hx : Legal x) :
    mean x = 1 + chance x * (if ranked x = beta then 0 else mean (ranked x)) +
      (1 - chance x) * mean (failure x) := by
  have hs : Tendsto (fun n => if ranked x = beta then 0 else truncated n (ranked x))
      atTop (𝓝 (if ranked x = beta then 0 else mean (ranked x))) := by
    by_cases ht : ranked x = beta
    · simp only [ite_eq_left ht]
      exact tendsto_const_nhds
    · simp only [ite_eq_right ht]
      exact converges hx.rank
  have h₁ : Tendsto (fun n => truncated (n+1) x) atTop (𝓝 (mean x)) :=
    (converges hx).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique h₁
  simp only [truncated]
  exact ((hs.const_mul (chance x)).const_add 1).add
    ((converges hx.fail).const_mul (1 - chance x))

end ReturnTime

open ReturnTime in
theorem waiting : ∃ (J : State → ℝ) (B : ℝ), ∀ x, Legal x → 1 ≤ J x ∧ J x ≤ B ∧
    J x = 1 + chance x * (if ranked x = beta then 0 else J (ranked x)) +
      (1 - chance x) * J (failure x) := by
  refine ⟨mean, cap, fun x hx => ⟨?_, ?_, stopped_eq hx⟩⟩
  · exact le_ciSup_of_le (bounded hx) 1 (one x).ge
  · exact ciSup_le (uniform_bound hx)

end Channels
end
