import CapTwoLadderData
import SixTransfer
import Mathlib.Tactic.Ring

noncomputable section
open Polynomial
namespace Cap2Observed

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option linter.unnecessarySeqFocus false

private theorem observed_0 (n : ℕ) :
    Six.output 2 (n + 0 + 1) = (1) * Six.future 2 n (.joint 1) +
      (1) * Six.future 2 n (.split 0 0) := by
  norm_num [Six.output, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.slide, Six.State.flip, Six.State.link, Six.State.cap, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Nat.add_assoc, Prod.fst, Prod.snd] <;> ring

private theorem observed_1 (n : ℕ) :
    Six.output 2 (n + 1 + 1) = (1 + X ^ 1) * Six.future 2 n (.joint 1) +
      (2) * Six.future 2 n (.joint 2) +
      (1 + X ^ 1) * Six.future 2 n (.split 0 0) +
      (1) * Six.future 2 n (.split 0 1) +
      (1) * Six.future 2 n (.split 0 2) +
      (1) * Six.future 2 n (.split 1 0) +
      (1) * Six.future 2 n (.split 1 1) +
      (1) * Six.future 2 n (.split 2 0) := by
  rw [show n + 1 + 1 = (n + 1) + 0 + 1 by omega, observed_0]
  norm_num [Six.future, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.slide, Six.State.flip, Six.State.link, Six.State.cap, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Nat.add_assoc, Prod.fst, Prod.snd] <;> ring

private theorem observed_2 (n : ℕ) :
    Six.output 2 (n + 2 + 1) = (1 + 8 * X ^ 1 + 2 * X ^ 2) * Six.future 2 n (.joint 1) +
      (2 + 6 * X ^ 1) * Six.future 2 n (.joint 2) +
      (1 + 8 * X ^ 1 + 2 * X ^ 2) * Six.future 2 n (.split 0 0) +
      (1 + 3 * X ^ 1) * Six.future 2 n (.split 0 1) +
      (2 + 2 * X ^ 1) * Six.future 2 n (.split 0 2) +
      (1 + 3 * X ^ 1) * Six.future 2 n (.split 1 0) +
      (1 + X ^ 1) * Six.future 2 n (.split 1 1) +
      (1) * Six.future 2 n (.split 1 2) +
      (2 + 2 * X ^ 1) * Six.future 2 n (.split 2 0) +
      (1) * Six.future 2 n (.split 2 1) +
      (1) * Six.future 2 n (.split 2 2) := by
  rw [show n + 2 + 1 = (n + 1) + 1 + 1 by omega, observed_1]
  norm_num [Six.future, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.slide, Six.State.flip, Six.State.link, Six.State.cap, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Nat.add_assoc, Prod.fst, Prod.snd] <;> ring

private theorem observed_3 (n : ℕ) :
    Six.output 2 (n + 3 + 1) = (1 + 17 * X ^ 1 + 30 * X ^ 2 + 3 * X ^ 3) * Six.future 2 n (.joint 1) +
      (2 + 22 * X ^ 1 + 14 * X ^ 2) * Six.future 2 n (.joint 2) +
      (1 + 17 * X ^ 1 + 30 * X ^ 2 + 3 * X ^ 3) * Six.future 2 n (.split 0 0) +
      (1 + 11 * X ^ 1 + 7 * X ^ 2) * Six.future 2 n (.split 0 1) +
      (2 + 13 * X ^ 1 + 3 * X ^ 2) * Six.future 2 n (.split 0 2) +
      (1 + 11 * X ^ 1 + 7 * X ^ 2) * Six.future 2 n (.split 1 0) +
      (1 + 8 * X ^ 1 + 2 * X ^ 2) * Six.future 2 n (.split 1 1) +
      (1 + 3 * X ^ 1) * Six.future 2 n (.split 1 2) +
      (2 + 13 * X ^ 1 + 3 * X ^ 2) * Six.future 2 n (.split 2 0) +
      (1 + 3 * X ^ 1) * Six.future 2 n (.split 2 1) +
      (1 + X ^ 1) * Six.future 2 n (.split 2 2) := by
  rw [show n + 3 + 1 = (n + 1) + 2 + 1 by omega, observed_2]
  norm_num [Six.future, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.slide, Six.State.flip, Six.State.link, Six.State.cap, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Nat.add_assoc, Prod.fst, Prod.snd] <;> ring

private theorem observed_4 (n : ℕ) :
    Six.output 2 (n + 4 + 1) = (1 + 26 * X ^ 1 + 121 * X ^ 2 + 82 * X ^ 3 + 5 * X ^ 4) * Six.future 2 n (.joint 1) +
      (2 + 40 * X ^ 1 + 108 * X ^ 2 + 26 * X ^ 3) * Six.future 2 n (.joint 2) +
      (1 + 26 * X ^ 1 + 121 * X ^ 2 + 82 * X ^ 3 + 5 * X ^ 4) * Six.future 2 n (.split 0 0) +
      (1 + 20 * X ^ 1 + 54 * X ^ 2 + 13 * X ^ 3) * Six.future 2 n (.split 0 1) +
      (2 + 30 * X ^ 1 + 48 * X ^ 2 + 5 * X ^ 3) * Six.future 2 n (.split 0 2) +
      (1 + 20 * X ^ 1 + 54 * X ^ 2 + 13 * X ^ 3) * Six.future 2 n (.split 1 0) +
      (1 + 17 * X ^ 1 + 30 * X ^ 2 + 3 * X ^ 3) * Six.future 2 n (.split 1 1) +
      (1 + 11 * X ^ 1 + 7 * X ^ 2) * Six.future 2 n (.split 1 2) +
      (2 + 30 * X ^ 1 + 48 * X ^ 2 + 5 * X ^ 3) * Six.future 2 n (.split 2 0) +
      (1 + 11 * X ^ 1 + 7 * X ^ 2) * Six.future 2 n (.split 2 1) +
      (1 + 8 * X ^ 1 + 2 * X ^ 2) * Six.future 2 n (.split 2 2) := by
  rw [show n + 4 + 1 = (n + 1) + 3 + 1 by omega, observed_3]
  norm_num [Six.future, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.slide, Six.State.flip, Six.State.link, Six.State.cap, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Nat.add_assoc, Prod.fst, Prod.snd] <;> ring

private theorem observed_5 (n : ℕ) :
    Six.output 2 (n + 5 + 1) = (1 + 35 * X ^ 1 + 291 * X ^ 2 + 562 * X ^ 3 + 195 * X ^ 4 + 8 * X ^ 5) * Six.future 2 n (.joint 1) +
      (2 + 58 * X ^ 1 + 342 * X ^ 2 + 368 * X ^ 3 + 46 * X ^ 4) * Six.future 2 n (.joint 2) +
      (1 + 35 * X ^ 1 + 291 * X ^ 2 + 562 * X ^ 3 + 195 * X ^ 4 + 8 * X ^ 5) * Six.future 2 n (.split 0 0) +
      (1 + 29 * X ^ 1 + 171 * X ^ 2 + 184 * X ^ 3 + 23 * X ^ 4) * Six.future 2 n (.split 0 1) +
      (2 + 48 * X ^ 1 + 203 * X ^ 2 + 132 * X ^ 3 + 8 * X ^ 4) * Six.future 2 n (.split 0 2) +
      (1 + 29 * X ^ 1 + 171 * X ^ 2 + 184 * X ^ 3 + 23 * X ^ 4) * Six.future 2 n (.split 1 0) +
      (1 + 26 * X ^ 1 + 121 * X ^ 2 + 82 * X ^ 3 + 5 * X ^ 4) * Six.future 2 n (.split 1 1) +
      (1 + 20 * X ^ 1 + 54 * X ^ 2 + 13 * X ^ 3) * Six.future 2 n (.split 1 2) +
      (2 + 48 * X ^ 1 + 203 * X ^ 2 + 132 * X ^ 3 + 8 * X ^ 4) * Six.future 2 n (.split 2 0) +
      (1 + 20 * X ^ 1 + 54 * X ^ 2 + 13 * X ^ 3) * Six.future 2 n (.split 2 1) +
      (1 + 17 * X ^ 1 + 30 * X ^ 2 + 3 * X ^ 3) * Six.future 2 n (.split 2 2) := by
  rw [show n + 5 + 1 = (n + 1) + 4 + 1 by omega, observed_4]
  norm_num [Six.future, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.slide, Six.State.flip, Six.State.link, Six.State.cap, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Nat.add_assoc, Prod.fst, Prod.snd] <;> ring

private theorem observed_6 (n : ℕ) :
    Six.output 2 (n + 6 + 1) = (1 + 44 * X ^ 1 + 542 * X ^ 2 + 2026 * X ^ 3 + 2016 * X ^ 4 + 422 * X ^ 5 + 13 * X ^ 6) * Six.future 2 n (.joint 1) +
      (2 + 76 * X ^ 1 + 736 * X ^ 2 + 1872 * X ^ 3 + 1022 * X ^ 4 + 78 * X ^ 5) * Six.future 2 n (.joint 2) +
      (1 + 44 * X ^ 1 + 542 * X ^ 2 + 2026 * X ^ 3 + 2016 * X ^ 4 + 422 * X ^ 5 + 13 * X ^ 6) * Six.future 2 n (.split 0 0) +
      (1 + 38 * X ^ 1 + 368 * X ^ 2 + 936 * X ^ 3 + 511 * X ^ 4 + 39 * X ^ 5) * Six.future 2 n (.split 0 1) +
      (2 + 66 * X ^ 1 + 508 * X ^ 2 + 921 * X ^ 3 + 313 * X ^ 4 + 13 * X ^ 5) * Six.future 2 n (.split 0 2) +
      (1 + 38 * X ^ 1 + 368 * X ^ 2 + 936 * X ^ 3 + 511 * X ^ 4 + 39 * X ^ 5) * Six.future 2 n (.split 1 0) +
      (1 + 35 * X ^ 1 + 291 * X ^ 2 + 562 * X ^ 3 + 195 * X ^ 4 + 8 * X ^ 5) * Six.future 2 n (.split 1 1) +
      (1 + 29 * X ^ 1 + 171 * X ^ 2 + 184 * X ^ 3 + 23 * X ^ 4) * Six.future 2 n (.split 1 2) +
      (2 + 66 * X ^ 1 + 508 * X ^ 2 + 921 * X ^ 3 + 313 * X ^ 4 + 13 * X ^ 5) * Six.future 2 n (.split 2 0) +
      (1 + 29 * X ^ 1 + 171 * X ^ 2 + 184 * X ^ 3 + 23 * X ^ 4) * Six.future 2 n (.split 2 1) +
      (1 + 26 * X ^ 1 + 121 * X ^ 2 + 82 * X ^ 3 + 5 * X ^ 4) * Six.future 2 n (.split 2 2) := by
  rw [show n + 6 + 1 = (n + 1) + 5 + 1 by omega, observed_5]
  norm_num [Six.future, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.slide, Six.State.flip, Six.State.link, Six.State.cap, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Nat.add_assoc, Prod.fst, Prod.snd] <;> ring

theorem graph_rows : CapTwoLadder.Rows (Six.poly 2) where
  init0 := by rw [Six.poly_output]; rfl
  init1 := by
    rw [Six.poly_output, observed_0 0]
    norm_num [Six.future, Six.State.finish] <;> ring
  init2 := by
    rw [Six.poly_output, observed_1 0]
    norm_num [Six.future, Six.State.finish] <;> ring
  init3 := by
    rw [Six.poly_output, observed_2 0]
    norm_num [Six.future, Six.State.finish] <;> ring
  init4 := by
    rw [Six.poly_output, observed_3 0]
    norm_num [Six.future, Six.State.finish] <;> ring
  init5 := by
    rw [Six.poly_output, observed_4 0]
    norm_num [Six.future, Six.State.finish] <;> ring
  recur n := by
    simp only [Six.poly_output]
    cases n with
    | zero =>
      rw [observed_0 0]
      rw [observed_1 0]
      rw [observed_2 0]
      rw [observed_3 0]
      rw [observed_4 0]
      rw [observed_5 0]
      norm_num [Six.output, Six.future, Six.State.finish] <;> ring
    | succ n =>
      simp only [show n.succ + 1 = n + 1 + 1 by omega, show n.succ + 2 = n + 2 + 1 by omega, show n.succ + 3 = n + 3 + 1 by omega, show n.succ + 4 = n + 4 + 1 by omega, show n.succ + 5 = n + 5 + 1 by omega, show n.succ + 6 = n + 6 + 1 by omega]
      rw [observed_6 n, observed_5 n, observed_4 n, observed_3 n, observed_2 n, observed_1 n, observed_0 n]
      ring

#print axioms graph_rows

end Cap2Observed
