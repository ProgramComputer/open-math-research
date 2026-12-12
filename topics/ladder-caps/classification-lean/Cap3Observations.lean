import LadderData
import SixTransfer
import Mathlib.Tactic.Ring

noncomputable section
open Polynomial
namespace Cap3Observed

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option linter.unnecessarySeqFocus false

private theorem observed_0 (n : ℕ) :
    Six.output 3 (n + 0 + 1) = (1) * Six.future 3 n (.joint 1) +
      (1) * Six.future 3 n (.split 0 0) := by
  norm_num [Six.output, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.slide, Six.State.flip, Six.State.link, Six.State.cap, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Nat.add_assoc, Prod.fst, Prod.snd] <;> ring

private theorem observed_1 (n : ℕ) :
    Six.output 3 (n + 1 + 1) = (1 + X ^ 1) * Six.future 3 n (.joint 1) +
      (2) * Six.future 3 n (.joint 2) +
      (4) * Six.future 3 n (.joint 3) +
      (1 + X ^ 1) * Six.future 3 n (.split 0 0) +
      (1) * Six.future 3 n (.split 0 1) +
      (1) * Six.future 3 n (.split 0 2) +
      (1) * Six.future 3 n (.split 1 0) +
      (1) * Six.future 3 n (.split 1 1) +
      (1) * Six.future 3 n (.split 2 0) := by
  rw [show n + 1 + 1 = (n + 1) + 0 + 1 by omega, observed_0]
  norm_num [Six.future, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.slide, Six.State.flip, Six.State.link, Six.State.cap, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Nat.add_assoc, Prod.fst, Prod.snd] <;> ring

private theorem observed_2 (n : ℕ) :
    Six.output 3 (n + 2 + 1) = (1 + 12 * X ^ 1 + 2 * X ^ 2) * Six.future 3 n (.joint 1) +
      (2 + 6 * X ^ 1) * Six.future 3 n (.joint 2) +
      (6 + 6 * X ^ 1) * Six.future 3 n (.joint 3) +
      (1 + 12 * X ^ 1 + 2 * X ^ 2) * Six.future 3 n (.split 0 0) +
      (1 + 3 * X ^ 1) * Six.future 3 n (.split 0 1) +
      (2 + 2 * X ^ 1) * Six.future 3 n (.split 0 2) +
      (3) * Six.future 3 n (.split 0 3) +
      (1 + 3 * X ^ 1) * Six.future 3 n (.split 1 0) +
      (1 + X ^ 1) * Six.future 3 n (.split 1 1) +
      (1) * Six.future 3 n (.split 1 2) +
      (1) * Six.future 3 n (.split 1 3) +
      (2 + 2 * X ^ 1) * Six.future 3 n (.split 2 0) +
      (1) * Six.future 3 n (.split 2 1) +
      (1) * Six.future 3 n (.split 2 2) +
      (3) * Six.future 3 n (.split 3 0) +
      (1) * Six.future 3 n (.split 3 1) := by
  rw [show n + 2 + 1 = (n + 1) + 1 + 1 by omega, observed_1]
  norm_num [Six.future, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.slide, Six.State.flip, Six.State.link, Six.State.cap, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Nat.add_assoc, Prod.fst, Prod.snd] <;> ring

private theorem observed_3 (n : ℕ) :
    Six.output 3 (n + 3 + 1) = (1 + 33 * X ^ 1 + 42 * X ^ 2 + 3 * X ^ 3) * Six.future 3 n (.joint 1) +
      (2 + 36 * X ^ 1 + 14 * X ^ 2) * Six.future 3 n (.joint 2) +
      (6 + 60 * X ^ 1 + 10 * X ^ 2) * Six.future 3 n (.joint 3) +
      (1 + 33 * X ^ 1 + 42 * X ^ 2 + 3 * X ^ 3) * Six.future 3 n (.split 0 0) +
      (1 + 18 * X ^ 1 + 7 * X ^ 2) * Six.future 3 n (.split 0 1) +
      (2 + 18 * X ^ 1 + 3 * X ^ 2) * Six.future 3 n (.split 0 2) +
      (4 + 10 * X ^ 1) * Six.future 3 n (.split 0 3) +
      (1 + 18 * X ^ 1 + 7 * X ^ 2) * Six.future 3 n (.split 1 0) +
      (1 + 12 * X ^ 1 + 2 * X ^ 2) * Six.future 3 n (.split 1 1) +
      (1 + 3 * X ^ 1) * Six.future 3 n (.split 1 2) +
      (2 + 2 * X ^ 1) * Six.future 3 n (.split 1 3) +
      (2 + 18 * X ^ 1 + 3 * X ^ 2) * Six.future 3 n (.split 2 0) +
      (1 + 3 * X ^ 1) * Six.future 3 n (.split 2 1) +
      (1 + X ^ 1) * Six.future 3 n (.split 2 2) +
      (1) * Six.future 3 n (.split 2 3) +
      (4 + 10 * X ^ 1) * Six.future 3 n (.split 3 0) +
      (2 + 2 * X ^ 1) * Six.future 3 n (.split 3 1) +
      (1) * Six.future 3 n (.split 3 2) +
      (1) * Six.future 3 n (.split 3 3) := by
  rw [show n + 3 + 1 = (n + 1) + 2 + 1 by omega, observed_2]
  norm_num [Six.future, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.slide, Six.State.flip, Six.State.link, Six.State.cap, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Nat.add_assoc, Prod.fst, Prod.snd] <;> ring

private theorem observed_4 (n : ℕ) :
    Six.output 3 (n + 4 + 1) = (1 + 56 * X ^ 1 + 274 * X ^ 2 + 112 * X ^ 3 + 5 * X ^ 4) * Six.future 3 n (.joint 1) +
      (2 + 80 * X ^ 1 + 176 * X ^ 2 + 26 * X ^ 3) * Six.future 3 n (.joint 2) +
      (6 + 176 * X ^ 1 + 216 * X ^ 2 + 16 * X ^ 3) * Six.future 3 n (.joint 3) +
      (1 + 56 * X ^ 1 + 274 * X ^ 2 + 112 * X ^ 3 + 5 * X ^ 4) * Six.future 3 n (.split 0 0) +
      (1 + 40 * X ^ 1 + 88 * X ^ 2 + 13 * X ^ 3) * Six.future 3 n (.split 0 1) +
      (2 + 55 * X ^ 1 + 66 * X ^ 2 + 5 * X ^ 3) * Six.future 3 n (.split 0 2) +
      (4 + 57 * X ^ 1 + 21 * X ^ 2) * Six.future 3 n (.split 0 3) +
      (1 + 40 * X ^ 1 + 88 * X ^ 2 + 13 * X ^ 3) * Six.future 3 n (.split 1 0) +
      (1 + 33 * X ^ 1 + 42 * X ^ 2 + 3 * X ^ 3) * Six.future 3 n (.split 1 1) +
      (1 + 18 * X ^ 1 + 7 * X ^ 2) * Six.future 3 n (.split 1 2) +
      (2 + 18 * X ^ 1 + 3 * X ^ 2) * Six.future 3 n (.split 1 3) +
      (2 + 55 * X ^ 1 + 66 * X ^ 2 + 5 * X ^ 3) * Six.future 3 n (.split 2 0) +
      (1 + 18 * X ^ 1 + 7 * X ^ 2) * Six.future 3 n (.split 2 1) +
      (1 + 12 * X ^ 1 + 2 * X ^ 2) * Six.future 3 n (.split 2 2) +
      (1 + 3 * X ^ 1) * Six.future 3 n (.split 2 3) +
      (4 + 57 * X ^ 1 + 21 * X ^ 2) * Six.future 3 n (.split 3 0) +
      (2 + 18 * X ^ 1 + 3 * X ^ 2) * Six.future 3 n (.split 3 1) +
      (1 + 3 * X ^ 1) * Six.future 3 n (.split 3 2) +
      (1 + X ^ 1) * Six.future 3 n (.split 3 3) := by
  rw [show n + 4 + 1 = (n + 1) + 3 + 1 by omega, observed_3]
  norm_num [Six.future, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.slide, Six.State.flip, Six.State.link, Six.State.cap, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Nat.add_assoc, Prod.fst, Prod.snd] <;> ring

private theorem observed_5 (n : ℕ) :
    Six.output 3 (n + 5 + 1) = (1 + 79 * X ^ 1 + 901 * X ^ 2 + 1252 * X ^ 3 + 259 * X ^ 4 + 8 * X ^ 5) * Six.future 3 n (.joint 1) +
      (2 + 126 * X ^ 1 + 852 * X ^ 2 + 574 * X ^ 3 + 46 * X ^ 4) * Six.future 3 n (.joint 2) +
      (6 + 312 * X ^ 1 + 1410 * X ^ 2 + 578 * X ^ 3 + 26 * X ^ 4) * Six.future 3 n (.joint 3) +
      (1 + 79 * X ^ 1 + 901 * X ^ 2 + 1252 * X ^ 3 + 259 * X ^ 4 + 8 * X ^ 5) * Six.future 3 n (.split 0 0) +
      (1 + 63 * X ^ 1 + 426 * X ^ 2 + 287 * X ^ 3 + 23 * X ^ 4) * Six.future 3 n (.split 0 1) +
      (2 + 100 * X ^ 1 + 431 * X ^ 2 + 177 * X ^ 3 + 8 * X ^ 4) * Six.future 3 n (.split 0 2) +
      (4 + 138 * X ^ 1 + 275 * X ^ 2 + 40 * X ^ 3) * Six.future 3 n (.split 0 3) +
      (1 + 63 * X ^ 1 + 426 * X ^ 2 + 287 * X ^ 3 + 23 * X ^ 4) * Six.future 3 n (.split 1 0) +
      (1 + 56 * X ^ 1 + 274 * X ^ 2 + 112 * X ^ 3 + 5 * X ^ 4) * Six.future 3 n (.split 1 1) +
      (1 + 40 * X ^ 1 + 88 * X ^ 2 + 13 * X ^ 3) * Six.future 3 n (.split 1 2) +
      (2 + 55 * X ^ 1 + 66 * X ^ 2 + 5 * X ^ 3) * Six.future 3 n (.split 1 3) +
      (2 + 100 * X ^ 1 + 431 * X ^ 2 + 177 * X ^ 3 + 8 * X ^ 4) * Six.future 3 n (.split 2 0) +
      (1 + 40 * X ^ 1 + 88 * X ^ 2 + 13 * X ^ 3) * Six.future 3 n (.split 2 1) +
      (1 + 33 * X ^ 1 + 42 * X ^ 2 + 3 * X ^ 3) * Six.future 3 n (.split 2 2) +
      (1 + 18 * X ^ 1 + 7 * X ^ 2) * Six.future 3 n (.split 2 3) +
      (4 + 138 * X ^ 1 + 275 * X ^ 2 + 40 * X ^ 3) * Six.future 3 n (.split 3 0) +
      (2 + 55 * X ^ 1 + 66 * X ^ 2 + 5 * X ^ 3) * Six.future 3 n (.split 3 1) +
      (1 + 18 * X ^ 1 + 7 * X ^ 2) * Six.future 3 n (.split 3 2) +
      (1 + 12 * X ^ 1 + 2 * X ^ 2) * Six.future 3 n (.split 3 3) := by
  rw [show n + 5 + 1 = (n + 1) + 4 + 1 by omega, observed_4]
  norm_num [Six.future, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.slide, Six.State.flip, Six.State.link, Six.State.cap, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Nat.add_assoc, Prod.fst, Prod.snd] <;> ring

private theorem observed_6 (n : ℕ) :
    Six.output 3 (n + 6 + 1) = (1 + 102 * X ^ 1 + 2031 * X ^ 2 + 7006 * X ^ 3 + 4311 * X ^ 4 + 552 * X ^ 5 + 13 * X ^ 6) * Six.future 3 n (.joint 1) +
      (2 + 172 * X ^ 1 + 2404 * X ^ 2 + 4768 * X ^ 3 + 1526 * X ^ 4 + 78 * X ^ 5) * Six.future 3 n (.joint 2) +
      (6 + 450 * X ^ 1 + 4758 * X ^ 2 + 6438 * X ^ 3 + 1342 * X ^ 4 + 42 * X ^ 5) * Six.future 3 n (.joint 3) +
      (1 + 102 * X ^ 1 + 2031 * X ^ 2 + 7006 * X ^ 3 + 4311 * X ^ 4 + 552 * X ^ 5 + 13 * X ^ 6) * Six.future 3 n (.split 0 0) +
      (1 + 86 * X ^ 1 + 1202 * X ^ 2 + 2384 * X ^ 3 + 763 * X ^ 4 + 39 * X ^ 5) * Six.future 3 n (.split 0 1) +
      (2 + 146 * X ^ 1 + 1478 * X ^ 2 + 1967 * X ^ 3 + 412 * X ^ 4 + 13 * X ^ 5) * Six.future 3 n (.split 0 2) +
      (4 + 229 * X ^ 1 + 1374 * X ^ 2 + 888 * X ^ 3 + 70 * X ^ 4) * Six.future 3 n (.split 0 3) +
      (1 + 86 * X ^ 1 + 1202 * X ^ 2 + 2384 * X ^ 3 + 763 * X ^ 4 + 39 * X ^ 5) * Six.future 3 n (.split 1 0) +
      (1 + 79 * X ^ 1 + 901 * X ^ 2 + 1252 * X ^ 3 + 259 * X ^ 4 + 8 * X ^ 5) * Six.future 3 n (.split 1 1) +
      (1 + 63 * X ^ 1 + 426 * X ^ 2 + 287 * X ^ 3 + 23 * X ^ 4) * Six.future 3 n (.split 1 2) +
      (2 + 100 * X ^ 1 + 431 * X ^ 2 + 177 * X ^ 3 + 8 * X ^ 4) * Six.future 3 n (.split 1 3) +
      (2 + 146 * X ^ 1 + 1478 * X ^ 2 + 1967 * X ^ 3 + 412 * X ^ 4 + 13 * X ^ 5) * Six.future 3 n (.split 2 0) +
      (1 + 63 * X ^ 1 + 426 * X ^ 2 + 287 * X ^ 3 + 23 * X ^ 4) * Six.future 3 n (.split 2 1) +
      (1 + 56 * X ^ 1 + 274 * X ^ 2 + 112 * X ^ 3 + 5 * X ^ 4) * Six.future 3 n (.split 2 2) +
      (1 + 40 * X ^ 1 + 88 * X ^ 2 + 13 * X ^ 3) * Six.future 3 n (.split 2 3) +
      (4 + 229 * X ^ 1 + 1374 * X ^ 2 + 888 * X ^ 3 + 70 * X ^ 4) * Six.future 3 n (.split 3 0) +
      (2 + 100 * X ^ 1 + 431 * X ^ 2 + 177 * X ^ 3 + 8 * X ^ 4) * Six.future 3 n (.split 3 1) +
      (1 + 40 * X ^ 1 + 88 * X ^ 2 + 13 * X ^ 3) * Six.future 3 n (.split 3 2) +
      (1 + 33 * X ^ 1 + 42 * X ^ 2 + 3 * X ^ 3) * Six.future 3 n (.split 3 3) := by
  rw [show n + 6 + 1 = (n + 1) + 5 + 1 by omega, observed_5]
  norm_num [Six.future, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.slide, Six.State.flip, Six.State.link, Six.State.cap, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Nat.add_assoc, Prod.fst, Prod.snd] <;> ring

private theorem observed_7 (n : ℕ) :
    Six.output 3 (n + 7 + 1) = (1 + 125 * X ^ 1 + 3688 * X ^ 2 + 24881 * X ^ 3 + 36108 * X ^ 4 + 12542 * X ^ 5 + 1115 * X ^ 6 + 21 * X ^ 7) * Six.future 3 n (.joint 1) +
      (2 + 218 * X ^ 1 + 4984 * X ^ 2 + 22120 * X ^ 3 + 19100 * X ^ 4 + 3594 * X ^ 5 + 130 * X ^ 6) * Six.future 3 n (.joint 2) +
      (6 + 588 * X ^ 1 + 11012 * X ^ 2 + 36308 * X ^ 3 + 22202 * X ^ 4 + 2866 * X ^ 5 + 68 * X ^ 6) * Six.future 3 n (.joint 3) +
      (1 + 125 * X ^ 1 + 3688 * X ^ 2 + 24881 * X ^ 3 + 36108 * X ^ 4 + 12542 * X ^ 5 + 1115 * X ^ 6 + 21 * X ^ 7) * Six.future 3 n (.split 0 0) +
      (1 + 109 * X ^ 1 + 2492 * X ^ 2 + 11060 * X ^ 3 + 9550 * X ^ 4 + 1797 * X ^ 5 + 65 * X ^ 6) * Six.future 3 n (.split 0 1) +
      (2 + 192 * X ^ 1 + 3475 * X ^ 2 + 11148 * X ^ 3 + 6790 * X ^ 4 + 881 * X ^ 5 + 21 * X ^ 6) * Six.future 3 n (.split 0 2) +
      (4 + 321 * X ^ 1 + 4041 * X ^ 2 + 7523 * X ^ 3 + 2350 * X ^ 4 + 119 * X ^ 5) * Six.future 3 n (.split 0 3) +
      (1 + 109 * X ^ 1 + 2492 * X ^ 2 + 11060 * X ^ 3 + 9550 * X ^ 4 + 1797 * X ^ 5 + 65 * X ^ 6) * Six.future 3 n (.split 1 0) +
      (1 + 102 * X ^ 1 + 2031 * X ^ 2 + 7006 * X ^ 3 + 4311 * X ^ 4 + 552 * X ^ 5 + 13 * X ^ 6) * Six.future 3 n (.split 1 1) +
      (1 + 86 * X ^ 1 + 1202 * X ^ 2 + 2384 * X ^ 3 + 763 * X ^ 4 + 39 * X ^ 5) * Six.future 3 n (.split 1 2) +
      (2 + 146 * X ^ 1 + 1478 * X ^ 2 + 1967 * X ^ 3 + 412 * X ^ 4 + 13 * X ^ 5) * Six.future 3 n (.split 1 3) +
      (2 + 192 * X ^ 1 + 3475 * X ^ 2 + 11148 * X ^ 3 + 6790 * X ^ 4 + 881 * X ^ 5 + 21 * X ^ 6) * Six.future 3 n (.split 2 0) +
      (1 + 86 * X ^ 1 + 1202 * X ^ 2 + 2384 * X ^ 3 + 763 * X ^ 4 + 39 * X ^ 5) * Six.future 3 n (.split 2 1) +
      (1 + 79 * X ^ 1 + 901 * X ^ 2 + 1252 * X ^ 3 + 259 * X ^ 4 + 8 * X ^ 5) * Six.future 3 n (.split 2 2) +
      (1 + 63 * X ^ 1 + 426 * X ^ 2 + 287 * X ^ 3 + 23 * X ^ 4) * Six.future 3 n (.split 2 3) +
      (4 + 321 * X ^ 1 + 4041 * X ^ 2 + 7523 * X ^ 3 + 2350 * X ^ 4 + 119 * X ^ 5) * Six.future 3 n (.split 3 0) +
      (2 + 146 * X ^ 1 + 1478 * X ^ 2 + 1967 * X ^ 3 + 412 * X ^ 4 + 13 * X ^ 5) * Six.future 3 n (.split 3 1) +
      (1 + 63 * X ^ 1 + 426 * X ^ 2 + 287 * X ^ 3 + 23 * X ^ 4) * Six.future 3 n (.split 3 2) +
      (1 + 56 * X ^ 1 + 274 * X ^ 2 + 112 * X ^ 3 + 5 * X ^ 4) * Six.future 3 n (.split 3 3) := by
  rw [show n + 7 + 1 = (n + 1) + 6 + 1 by omega, observed_6]
  norm_num [Six.future, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.slide, Six.State.flip, Six.State.link, Six.State.cap, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Nat.add_assoc, Prod.fst, Prod.snd] <;> ring

private theorem observed_8 (n : ℕ) :
    Six.output 3 (n + 8 + 1) = (1 + 148 * X ^ 1 + 5874 * X ^ 2 + 65408 * X ^ 3 + 188297 * X ^ 4 + 144978 * X ^ 5 + 32682 * X ^ 6 + 2170 * X ^ 7 + 34 * X ^ 8) * Six.future 3 n (.joint 1) +
      (2 + 264 * X ^ 1 + 8620 * X ^ 2 + 69778 * X ^ 3 + 131678 * X ^ 4 + 62464 * X ^ 5 + 7824 * X ^ 6 + 214 * X ^ 7) * Six.future 3 n (.joint 2) +
      (6 + 726 * X ^ 1 + 20404 * X ^ 2 + 131066 * X ^ 3 + 186246 * X ^ 4 + 64734 * X ^ 5 + 5798 * X ^ 6 + 110 * X ^ 7) * Six.future 3 n (.joint 3) +
      (1 + 148 * X ^ 1 + 5874 * X ^ 2 + 65408 * X ^ 3 + 188297 * X ^ 4 + 144978 * X ^ 5 + 32682 * X ^ 6 + 2170 * X ^ 7 + 34 * X ^ 8) * Six.future 3 n (.split 0 0) +
      (1 + 132 * X ^ 1 + 4310 * X ^ 2 + 34889 * X ^ 3 + 65839 * X ^ 4 + 31232 * X ^ 5 + 3912 * X ^ 6 + 107 * X ^ 7) * Six.future 3 n (.split 0 1) +
      (2 + 238 * X ^ 1 + 6514 * X ^ 2 + 40652 * X ^ 3 + 57015 * X ^ 4 + 19825 * X ^ 5 + 1784 * X ^ 6 + 34 * X ^ 7) * Six.future 3 n (.split 0 2) +
      (4 + 413 * X ^ 1 + 8687 * X ^ 2 + 35797 * X ^ 3 + 29813 * X ^ 4 + 5520 * X ^ 5 + 198 * X ^ 6) * Six.future 3 n (.split 0 3) +
      (1 + 132 * X ^ 1 + 4310 * X ^ 2 + 34889 * X ^ 3 + 65839 * X ^ 4 + 31232 * X ^ 5 + 3912 * X ^ 6 + 107 * X ^ 7) * Six.future 3 n (.split 1 0) +
      (1 + 125 * X ^ 1 + 3688 * X ^ 2 + 24881 * X ^ 3 + 36108 * X ^ 4 + 12542 * X ^ 5 + 1115 * X ^ 6 + 21 * X ^ 7) * Six.future 3 n (.split 1 1) +
      (1 + 109 * X ^ 1 + 2492 * X ^ 2 + 11060 * X ^ 3 + 9550 * X ^ 4 + 1797 * X ^ 5 + 65 * X ^ 6) * Six.future 3 n (.split 1 2) +
      (2 + 192 * X ^ 1 + 3475 * X ^ 2 + 11148 * X ^ 3 + 6790 * X ^ 4 + 881 * X ^ 5 + 21 * X ^ 6) * Six.future 3 n (.split 1 3) +
      (2 + 238 * X ^ 1 + 6514 * X ^ 2 + 40652 * X ^ 3 + 57015 * X ^ 4 + 19825 * X ^ 5 + 1784 * X ^ 6 + 34 * X ^ 7) * Six.future 3 n (.split 2 0) +
      (1 + 109 * X ^ 1 + 2492 * X ^ 2 + 11060 * X ^ 3 + 9550 * X ^ 4 + 1797 * X ^ 5 + 65 * X ^ 6) * Six.future 3 n (.split 2 1) +
      (1 + 102 * X ^ 1 + 2031 * X ^ 2 + 7006 * X ^ 3 + 4311 * X ^ 4 + 552 * X ^ 5 + 13 * X ^ 6) * Six.future 3 n (.split 2 2) +
      (1 + 86 * X ^ 1 + 1202 * X ^ 2 + 2384 * X ^ 3 + 763 * X ^ 4 + 39 * X ^ 5) * Six.future 3 n (.split 2 3) +
      (4 + 413 * X ^ 1 + 8687 * X ^ 2 + 35797 * X ^ 3 + 29813 * X ^ 4 + 5520 * X ^ 5 + 198 * X ^ 6) * Six.future 3 n (.split 3 0) +
      (2 + 192 * X ^ 1 + 3475 * X ^ 2 + 11148 * X ^ 3 + 6790 * X ^ 4 + 881 * X ^ 5 + 21 * X ^ 6) * Six.future 3 n (.split 3 1) +
      (1 + 86 * X ^ 1 + 1202 * X ^ 2 + 2384 * X ^ 3 + 763 * X ^ 4 + 39 * X ^ 5) * Six.future 3 n (.split 3 2) +
      (1 + 79 * X ^ 1 + 901 * X ^ 2 + 1252 * X ^ 3 + 259 * X ^ 4 + 8 * X ^ 5) * Six.future 3 n (.split 3 3) := by
  rw [show n + 8 + 1 = (n + 1) + 7 + 1 by omega, observed_7]
  norm_num [Six.future, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.slide, Six.State.flip, Six.State.link, Six.State.cap, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Nat.add_assoc, Prod.fst, Prod.snd] <;> ring

private theorem observed_9 (n : ℕ) :
    Six.output 3 (n + 9 + 1) = (1 + 171 * X ^ 1 + 8589 * X ^ 2 + 140408 * X ^ 3 + 698183 * X ^ 4 + 1038856 * X ^ 5 + 492896 * X ^ 6 + 78798 * X ^ 7 + 4110 * X ^ 8 + 55 * X ^ 9) * Six.future 3 n (.joint 1) +
      (2 + 310 * X ^ 1 + 13314 * X ^ 2 + 169838 * X ^ 3 + 599270 * X ^ 4 + 595290 * X ^ 5 + 178518 * X ^ 6 + 16128 * X ^ 7 + 350 * X ^ 8) * Six.future 3 n (.joint 2) +
      (6 + 864 * X ^ 1 + 32968 * X ^ 2 + 350720 * X ^ 3 + 979044 * X ^ 4 + 747272 * X ^ 5 + 168992 * X ^ 6 + 11296 * X ^ 7 + 178 * X ^ 8) * Six.future 3 n (.joint 3) +
      (1 + 171 * X ^ 1 + 8589 * X ^ 2 + 140408 * X ^ 3 + 698183 * X ^ 4 + 1038856 * X ^ 5 + 492896 * X ^ 6 + 78798 * X ^ 7 + 4110 * X ^ 8 + 55 * X ^ 9) * Six.future 3 n (.split 0 0) +
      (1 + 155 * X ^ 1 + 6657 * X ^ 2 + 84919 * X ^ 3 + 299635 * X ^ 4 + 297645 * X ^ 5 + 89259 * X ^ 6 + 8064 * X ^ 7 + 175 * X ^ 8) * Six.future 3 n (.split 0 1) +
      (2 + 284 * X ^ 1 + 10610 * X ^ 2 + 109952 * X ^ 3 + 301225 * X ^ 4 + 228658 * X ^ 5 + 51814 * X ^ 6 + 3478 * X ^ 7 + 55 * X ^ 8) * Six.future 3 n (.split 0 2) +
      (4 + 505 * X ^ 1 + 15431 * X ^ 2 + 116155 * X ^ 3 + 209143 * X ^ 4 + 96913 * X ^ 5 + 11996 * X ^ 6 + 326 * X ^ 7) * Six.future 3 n (.split 0 3) +
      (1 + 155 * X ^ 1 + 6657 * X ^ 2 + 84919 * X ^ 3 + 299635 * X ^ 4 + 297645 * X ^ 5 + 89259 * X ^ 6 + 8064 * X ^ 7 + 175 * X ^ 8) * Six.future 3 n (.split 1 0) +
      (1 + 148 * X ^ 1 + 5874 * X ^ 2 + 65408 * X ^ 3 + 188297 * X ^ 4 + 144978 * X ^ 5 + 32682 * X ^ 6 + 2170 * X ^ 7 + 34 * X ^ 8) * Six.future 3 n (.split 1 1) +
      (1 + 132 * X ^ 1 + 4310 * X ^ 2 + 34889 * X ^ 3 + 65839 * X ^ 4 + 31232 * X ^ 5 + 3912 * X ^ 6 + 107 * X ^ 7) * Six.future 3 n (.split 1 2) +
      (2 + 238 * X ^ 1 + 6514 * X ^ 2 + 40652 * X ^ 3 + 57015 * X ^ 4 + 19825 * X ^ 5 + 1784 * X ^ 6 + 34 * X ^ 7) * Six.future 3 n (.split 1 3) +
      (2 + 284 * X ^ 1 + 10610 * X ^ 2 + 109952 * X ^ 3 + 301225 * X ^ 4 + 228658 * X ^ 5 + 51814 * X ^ 6 + 3478 * X ^ 7 + 55 * X ^ 8) * Six.future 3 n (.split 2 0) +
      (1 + 132 * X ^ 1 + 4310 * X ^ 2 + 34889 * X ^ 3 + 65839 * X ^ 4 + 31232 * X ^ 5 + 3912 * X ^ 6 + 107 * X ^ 7) * Six.future 3 n (.split 2 1) +
      (1 + 125 * X ^ 1 + 3688 * X ^ 2 + 24881 * X ^ 3 + 36108 * X ^ 4 + 12542 * X ^ 5 + 1115 * X ^ 6 + 21 * X ^ 7) * Six.future 3 n (.split 2 2) +
      (1 + 109 * X ^ 1 + 2492 * X ^ 2 + 11060 * X ^ 3 + 9550 * X ^ 4 + 1797 * X ^ 5 + 65 * X ^ 6) * Six.future 3 n (.split 2 3) +
      (4 + 505 * X ^ 1 + 15431 * X ^ 2 + 116155 * X ^ 3 + 209143 * X ^ 4 + 96913 * X ^ 5 + 11996 * X ^ 6 + 326 * X ^ 7) * Six.future 3 n (.split 3 0) +
      (2 + 238 * X ^ 1 + 6514 * X ^ 2 + 40652 * X ^ 3 + 57015 * X ^ 4 + 19825 * X ^ 5 + 1784 * X ^ 6 + 34 * X ^ 7) * Six.future 3 n (.split 3 1) +
      (1 + 109 * X ^ 1 + 2492 * X ^ 2 + 11060 * X ^ 3 + 9550 * X ^ 4 + 1797 * X ^ 5 + 65 * X ^ 6) * Six.future 3 n (.split 3 2) +
      (1 + 102 * X ^ 1 + 2031 * X ^ 2 + 7006 * X ^ 3 + 4311 * X ^ 4 + 552 * X ^ 5 + 13 * X ^ 6) * Six.future 3 n (.split 3 3) := by
  rw [show n + 9 + 1 = (n + 1) + 8 + 1 by omega, observed_8]
  norm_num [Six.future, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.slide, Six.State.flip, Six.State.link, Six.State.cap, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Nat.add_assoc, Prod.fst, Prod.snd] <;> ring

private theorem observed_10 (n : ℕ) :
    Six.output 3 (n + 10 + 1) = (1 + 194 * X ^ 1 + 11833 * X ^ 2 + 262008 * X ^ 3 + 2019426 * X ^ 4 + 5205856 * X ^ 5 + 4614270 * X ^ 6 + 1489122 * X ^ 7 + 179400 * X ^ 8 + 7626 * X ^ 9 + 89 * X ^ 10) * Six.future 3 n (.joint 1) +
      (2 + 356 * X ^ 1 + 19066 * X ^ 2 + 346212 * X ^ 3 + 2018418 * X ^ 4 + 3697718 * X ^ 5 + 2232224 * X ^ 6 + 463734 * X ^ 7 + 31956 * X ^ 8 + 570 * X ^ 9) * Six.future 3 n (.joint 2) +
      (6 + 1002 * X ^ 1 + 48706 * X ^ 2 + 764866 * X ^ 3 + 3673900 * X ^ 4 + 5373016 * X ^ 5 + 2542172 * X ^ 6 + 408076 * X ^ 7 + 21412 * X ^ 8 + 288 * X ^ 9) * Six.future 3 n (.joint 3) +
      (1 + 194 * X ^ 1 + 11833 * X ^ 2 + 262008 * X ^ 3 + 2019426 * X ^ 4 + 5205856 * X ^ 5 + 4614270 * X ^ 6 + 1489122 * X ^ 7 + 179400 * X ^ 8 + 7626 * X ^ 9 + 89 * X ^ 10) * Six.future 3 n (.split 0 0) +
      (1 + 178 * X ^ 1 + 9533 * X ^ 2 + 173106 * X ^ 3 + 1009209 * X ^ 4 + 1848859 * X ^ 5 + 1116112 * X ^ 6 + 231867 * X ^ 7 + 15978 * X ^ 8 + 285 * X ^ 9) * Six.future 3 n (.split 0 1) +
      (2 + 330 * X ^ 1 + 15764 * X ^ 2 + 242025 * X ^ 3 + 1138767 * X ^ 4 + 1647652 * X ^ 5 + 778190 * X ^ 6 + 125240 * X ^ 7 + 6596 * X ^ 8 + 89 * X ^ 9) * Six.future 3 n (.split 0 2) +
      (4 + 597 * X ^ 1 + 24290 * X ^ 2 + 290280 * X ^ 3 + 971325 * X ^ 4 + 935445 * X ^ 5 + 275903 * X ^ 6 + 24698 * X ^ 7 + 533 * X ^ 8) * Six.future 3 n (.split 0 3) +
      (1 + 178 * X ^ 1 + 9533 * X ^ 2 + 173106 * X ^ 3 + 1009209 * X ^ 4 + 1848859 * X ^ 5 + 1116112 * X ^ 6 + 231867 * X ^ 7 + 15978 * X ^ 8 + 285 * X ^ 9) * Six.future 3 n (.split 1 0) +
      (1 + 171 * X ^ 1 + 8589 * X ^ 2 + 140408 * X ^ 3 + 698183 * X ^ 4 + 1038856 * X ^ 5 + 492896 * X ^ 6 + 78798 * X ^ 7 + 4110 * X ^ 8 + 55 * X ^ 9) * Six.future 3 n (.split 1 1) +
      (1 + 155 * X ^ 1 + 6657 * X ^ 2 + 84919 * X ^ 3 + 299635 * X ^ 4 + 297645 * X ^ 5 + 89259 * X ^ 6 + 8064 * X ^ 7 + 175 * X ^ 8) * Six.future 3 n (.split 1 2) +
      (2 + 284 * X ^ 1 + 10610 * X ^ 2 + 109952 * X ^ 3 + 301225 * X ^ 4 + 228658 * X ^ 5 + 51814 * X ^ 6 + 3478 * X ^ 7 + 55 * X ^ 8) * Six.future 3 n (.split 1 3) +
      (2 + 330 * X ^ 1 + 15764 * X ^ 2 + 242025 * X ^ 3 + 1138767 * X ^ 4 + 1647652 * X ^ 5 + 778190 * X ^ 6 + 125240 * X ^ 7 + 6596 * X ^ 8 + 89 * X ^ 9) * Six.future 3 n (.split 2 0) +
      (1 + 155 * X ^ 1 + 6657 * X ^ 2 + 84919 * X ^ 3 + 299635 * X ^ 4 + 297645 * X ^ 5 + 89259 * X ^ 6 + 8064 * X ^ 7 + 175 * X ^ 8) * Six.future 3 n (.split 2 1) +
      (1 + 148 * X ^ 1 + 5874 * X ^ 2 + 65408 * X ^ 3 + 188297 * X ^ 4 + 144978 * X ^ 5 + 32682 * X ^ 6 + 2170 * X ^ 7 + 34 * X ^ 8) * Six.future 3 n (.split 2 2) +
      (1 + 132 * X ^ 1 + 4310 * X ^ 2 + 34889 * X ^ 3 + 65839 * X ^ 4 + 31232 * X ^ 5 + 3912 * X ^ 6 + 107 * X ^ 7) * Six.future 3 n (.split 2 3) +
      (4 + 597 * X ^ 1 + 24290 * X ^ 2 + 290280 * X ^ 3 + 971325 * X ^ 4 + 935445 * X ^ 5 + 275903 * X ^ 6 + 24698 * X ^ 7 + 533 * X ^ 8) * Six.future 3 n (.split 3 0) +
      (2 + 284 * X ^ 1 + 10610 * X ^ 2 + 109952 * X ^ 3 + 301225 * X ^ 4 + 228658 * X ^ 5 + 51814 * X ^ 6 + 3478 * X ^ 7 + 55 * X ^ 8) * Six.future 3 n (.split 3 1) +
      (1 + 132 * X ^ 1 + 4310 * X ^ 2 + 34889 * X ^ 3 + 65839 * X ^ 4 + 31232 * X ^ 5 + 3912 * X ^ 6 + 107 * X ^ 7) * Six.future 3 n (.split 3 2) +
      (1 + 125 * X ^ 1 + 3688 * X ^ 2 + 24881 * X ^ 3 + 36108 * X ^ 4 + 12542 * X ^ 5 + 1115 * X ^ 6 + 21 * X ^ 7) * Six.future 3 n (.split 3 3) := by
  rw [show n + 10 + 1 = (n + 1) + 9 + 1 by omega, observed_9]
  norm_num [Six.future, Six.transfer, Six.move, Six.bridge, Six.accept, Six.State.slide, Six.State.flip, Six.State.link, Six.State.cap, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, Nat.add_assoc, Prod.fst, Prod.snd] <;> ring

theorem graph_rows : Ladder.Rows (Six.poly 3) where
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
  init6 := by
    rw [Six.poly_output, observed_5 0]
    norm_num [Six.future, Six.State.finish] <;> ring
  init7 := by
    rw [Six.poly_output, observed_6 0]
    norm_num [Six.future, Six.State.finish] <;> ring
  init8 := by
    rw [Six.poly_output, observed_7 0]
    norm_num [Six.future, Six.State.finish] <;> ring
  init9 := by
    rw [Six.poly_output, observed_8 0]
    norm_num [Six.future, Six.State.finish] <;> ring
  recur n := by
    simp only [Six.poly_output]
    cases n with
    | zero =>
      rw [observed_1 0]
      rw [observed_2 0]
      rw [observed_3 0]
      rw [observed_4 0]
      rw [observed_5 0]
      rw [observed_6 0]
      rw [observed_7 0]
      rw [observed_8 0]
      rw [observed_9 0]
      norm_num [Six.output, Six.future, Six.State.finish] <;> ring
    | succ n =>
      simp only [show n.succ + 1 = n + 1 + 1 by omega, show n.succ + 2 = n + 2 + 1 by omega, show n.succ + 3 = n + 3 + 1 by omega, show n.succ + 4 = n + 4 + 1 by omega, show n.succ + 5 = n + 5 + 1 by omega, show n.succ + 6 = n + 6 + 1 by omega, show n.succ + 7 = n + 7 + 1 by omega, show n.succ + 8 = n + 8 + 1 by omega, show n.succ + 9 = n + 9 + 1 by omega, show n.succ + 10 = n + 10 + 1 by omega]
      rw [observed_10 n, observed_9 n, observed_8 n, observed_7 n, observed_6 n, observed_5 n, observed_4 n, observed_3 n, observed_2 n, observed_0 n]
      ring

#print axioms graph_rows

end Cap3Observed
