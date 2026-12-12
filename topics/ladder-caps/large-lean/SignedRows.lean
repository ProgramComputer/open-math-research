import LadderMarkCoefficients
import MarkedStage
import Mathlib.Tactic

noncomputable section

open scoped Classical

namespace SignedRows
open LadderMark Polynomial

def signedDegree (ws : List Weight) (j : ℕ) : ℝ :=
  (ws.map fun w => if w.1 = j then (-1 : ℝ)^w.2 else 0).sum

def entry (c : ℝ) (ws : List Weight) : ℝ :=
  ∑ j ∈ Finset.range 4, |signedDegree ws j| * c^j

def states : Finset Stage := stages.toFinset

private theorem grouped (ws : List Weight) (f : ℕ → ℝ)
    (h : ∀ w ∈ ws, w.1 ≤ 3) :
    (ws.map fun w => (-1 : ℝ)^w.2 * f w.1).sum =
      ∑ j ∈ Finset.range 4, signedDegree ws j * f j := by
  induction ws with
  | nil => simp [signedDegree]
  | cons w ws ih =>
    have hw : w.1 ∈ Finset.range 4 := Finset.mem_range.mpr (Nat.lt_succ_of_le (h w (by simp)))
    have hTail : ∀ x ∈ ws, x.1 ≤ 3 := fun x hx => h x (by simp [hx])
    simp only [signedDegree,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]
    have ht := ih hTail
    unfold signedDegree at ht
    rw [← ht]
    congr 1
    simp only [ite_mul,zero_mul]
    rw [Finset.sum_ite_eq,if_pos hw]

private theorem grouped_bound {c : ℝ} (_hc : 0 ≤ c) (ws : List Weight)
    (h : ∀ w ∈ ws, w.1 ≤ 3) (f : ℕ → ℝ) {B : ℝ}
    (hf : ∀ j, |f j| ≤ B * c^j) :
    |(ws.map fun w => (-1 : ℝ)^w.2 * f w.1).sum| ≤ B * entry c ws := by
  rw [grouped ws f h,entry,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  calc
    _ ≤ |signedDegree ws j| * (B * c^j) := mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _)
    _ = _ := by ring

def envelope (c : ℝ) : ℕ → Stage → ℝ
  | 0, dst => entry c (startWeights dst)
  | n+1, dst => ∑ src ∈ states, envelope c n src * entry c (stepWeights src dst)

theorem entry_nonneg {c : ℝ} (hc : 0 ≤ c) (ws : List Weight) : 0 ≤ entry c ws :=
  Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (pow_nonneg hc _)

theorem envelope_nonneg {c : ℝ} (hc : 0 ≤ c) (n : ℕ) (dst : Stage) :
    0 ≤ envelope c n dst := by
  induction n generalizing dst with
  | zero => exact entry_nonneg hc _
  | succ n ih => exact Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (entry_nonneg hc _)

private theorem start_coeff (s : Stage) (k : ℕ) :
    rowC (-1 : ℝ) 0 s k = signedDegree (startWeights s) k := by
  simp only [rowC,signedDegree,eq_comm]

private theorem finish_coeff (n k : ℕ) :
    (markedU (-1 : ℝ) n).coeff k =
      ∑ src ∈ states, signedDegree (finishWeights src) 0 * rowC (-1 : ℝ) n src k := by
  rw [coeff_markedU,states,List.sum_toFinset _ stages_nodup]
  unfold markedC
  apply congrArg List.sum
  apply List.map_congr_left
  intro src _
  have h : (List.map (fun w => (-1 : ℝ)^w.2 * rowC (-1 : ℝ) n src k)
        (finishWeights src)).sum =
      (List.map (fun w => if w.1 = 0 then (-1 : ℝ)^w.2 else 0)
        (finishWeights src)).sum * rowC (-1 : ℝ) n src k := by
    rw [← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro w hw
    rw [if_pos (finish_red_eq _ hw)]
  exact h

private theorem step_abs {c : ℝ} (hc : 0 ≤ c) (n k : ℕ) (src dst : Stage)
    (hOld : ∀ i, |rowC (-1 : ℝ) n src i| * c^i ≤ envelope c n src) :
    |(List.map (fun w => if w.1 ≤ k then (-1 : ℝ)^w.2 *
        rowC (-1 : ℝ) n src (k-w.1) else 0) (stepWeights src dst)).sum| * c^k ≤
        envelope c n src * entry c (stepWeights src dst) := by
  have heq : (List.map (fun w => if w.1 ≤ k then (-1 : ℝ)^w.2 *
      rowC (-1 : ℝ) n src (k-w.1) else 0) (stepWeights src dst)).sum * c^k =
      (List.map (fun w => (-1 : ℝ)^w.2 * (if w.1 ≤ k then
        (rowC (-1 : ℝ) n src (k-w.1) * c^(k-w.1)) * c^w.1 else 0))
        (stepWeights src dst)).sum := by
    rw [← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro w _
    by_cases h : w.1 ≤ k
    · rw [if_pos h,if_pos h]
      have hs : c^k = c^(k-w.1)*c^w.1 := by rw [← pow_add,Nat.sub_add_cancel h]
      rw [hs]
      ring
    · simp [h]
  rw [← abs_of_nonneg (pow_nonneg hc k),← abs_mul,heq]
  apply grouped_bound hc _ (fun w hw => step_red_le src dst hw)
    (fun j => if j ≤ k then rowC (-1 : ℝ) n src (k-j) * c^(k-j) * c^j else 0)
  intro j
  split
  · rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hc _),abs_of_nonneg (pow_nonneg hc _)]
    exact mul_le_mul_of_nonneg_right (hOld _) (pow_nonneg hc _)
  · simpa using mul_nonneg (envelope_nonneg hc n src) (pow_nonneg hc j)

theorem row_coeff {c : ℝ} (hc : 0 ≤ c) (n k : ℕ) (s : Stage) :
    |rowC (-1 : ℝ) n s k| * c^k ≤ envelope c n s := by
  induction n generalizing s k with
  | zero =>
    rw [start_coeff,envelope,entry]
    by_cases hk : k ∈ Finset.range 4
    · exact Finset.single_le_sum (f := fun j => |signedDegree (startWeights s) j| * c^j)
        (fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hc _)) hk
    · have h : signedDegree (startWeights s) k = 0 := by
        unfold signedDegree
        have hg : (startWeights s).map
            (fun w => if w.1 = k then (-1 : ℝ)^w.2 else 0) =
            (startWeights s).map (fun _ => (0 : ℝ)) := by
          apply List.map_congr_left
          intro w hw
          have he := start_red_le s hw
          simp only [Finset.mem_range,not_lt] at hk
          exact if_neg (by omega)
        rw [hg]
        simp
      rw [h,abs_zero,zero_mul]
      exact entry_nonneg hc _
  | succ n ih =>
    rw [rowC,← List.sum_toFinset _ stages_nodup]
    apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hc _)).trans
    rw [Finset.sum_mul,envelope]
    apply Finset.sum_le_sum
    intro src _
    exact step_abs hc n k src s (fun i => ih i src)

theorem marked_coeff {c : ℝ} (hc : 0 ≤ c) (n k : ℕ) :
    |(markedU (-1 : ℝ) n).coeff k| * c^k ≤
      ∑ s ∈ states, envelope c n s * entry c (finishWeights s) := by
  rw [finish_coeff]
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hc _)).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s _
  rw [abs_mul,mul_assoc]
  apply (mul_le_mul_of_nonneg_left (row_coeff hc n k s) (abs_nonneg _)).trans
  rw [mul_comm |signedDegree _ _| _]
  apply mul_le_mul_of_nonneg_left _ (envelope_nonneg hc n s)
  unfold entry
  simpa using
    (Finset.single_le_sum (f := fun j => |signedDegree (finishWeights s) j| * c^j)
      (fun j _ => mul_nonneg (abs_nonneg _) (pow_nonneg hc _))
      (Finset.mem_range.mpr (by decide : 0 < 4)))

end SignedRows
