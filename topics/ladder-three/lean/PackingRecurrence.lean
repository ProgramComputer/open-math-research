import Packing
import LadderData

noncomputable section

open Polynomial

namespace LadderThree

set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Iterated scalar observations of the ten-state transfer. Each identity is
checked against one transfer step. -/
private theorem observed_1 (n : ℕ) :
    transferPolynomial (n + 1) 0 =
      (1 + X) * transferPolynomial n 0 +
      (4 * X) * transferPolynomial n 1 +
      (6 * X + X ^ 2) * transferPolynomial n 2 +
      (4 * X) * transferPolynomial n 3 +
      (4 * X + 2 * X ^ 2) * transferPolynomial n 4 +
      (2 * X + 3 * X ^ 2) * transferPolynomial n 5 +
      (2 * X) * transferPolynomial n 6 +
      (2 * X ^ 2) * transferPolynomial n 7 +
      (2 * X ^ 2) * transferPolynomial n 8 +
      (X ^ 2) * transferPolynomial n 9 := by
  simp only [transferPolynomial, transferStep, Matrix.cons_val]

private theorem observed_2 (n : ℕ) :
    transferPolynomial (n + 2) 0 =
      (1 + 12 * X + 2 * X ^ 2) * transferPolynomial n 0 +
      (12 * X + 10 * X ^ 2) * transferPolynomial n 1 +
      (8 * X + 18 * X ^ 2 + X ^ 3) * transferPolynomial n 2 +
      (6 * X + 10 * X ^ 2) * transferPolynomial n 3 +
      (4 * X + 22 * X ^ 2 + 2 * X ^ 3) * transferPolynomial n 4 +
      (2 * X + 16 * X ^ 2 + 3 * X ^ 3) * transferPolynomial n 5 +
      (2 * X + 6 * X ^ 2) * transferPolynomial n 6 +
      (6 * X ^ 2 + 2 * X ^ 3) * transferPolynomial n 7 +
      (4 * X ^ 2 + 2 * X ^ 3) * transferPolynomial n 8 +
      (X ^ 2 + X ^ 3) * transferPolynomial n 9 := by
  change transferPolynomial ((n + 1) + 1) 0 = _
  rw [observed_1 (n + 1)]
  simp only [transferPolynomial, transferStep, Matrix.cons_val]
  all_goals ring

private theorem observed_3 (n : ℕ) :
    transferPolynomial (n + 3) 0 =
      (1 + 33 * X + 42 * X ^ 2 + 3 * X ^ 3) * transferPolynomial n 0 +
      (14 * X + 92 * X ^ 2 + 20 * X ^ 3) * transferPolynomial n 1 +
      (8 * X + 107 * X ^ 2 + 47 * X ^ 3 + 2 * X ^ 4) * transferPolynomial n 2 +
      (6 * X + 72 * X ^ 2 + 20 * X ^ 3) * transferPolynomial n 3 +
      (4 * X + 86 * X ^ 2 + 70 * X ^ 3 + 4 * X ^ 4) * transferPolynomial n 4 +
      (2 * X + 48 * X ^ 2 + 67 * X ^ 3 + 6 * X ^ 4) * transferPolynomial n 5 +
      (2 * X + 36 * X ^ 2 + 14 * X ^ 3) * transferPolynomial n 6 +
      (8 * X ^ 2 + 34 * X ^ 3 + 4 * X ^ 4) * transferPolynomial n 7 +
      (4 * X ^ 2 + 30 * X ^ 3 + 4 * X ^ 4) * transferPolynomial n 8 +
      (X ^ 2 + 12 * X ^ 3 + 2 * X ^ 4) * transferPolynomial n 9 := by
  change transferPolynomial ((n + 1) + 2) 0 = _
  rw [observed_2 (n + 1)]
  simp only [transferPolynomial, transferStep, Matrix.cons_val]
  all_goals ring

private theorem observed_4 (n : ℕ) :
    transferPolynomial (n + 4) 0 =
      (1 + 56 * X + 274 * X ^ 2 + 112 * X ^ 3 + 5 * X ^ 4) * transferPolynomial n 0 +
      (14 * X + 304 * X ^ 2 + 350 * X ^ 3 + 36 * X ^ 4) * transferPolynomial n 1 +
      (8 * X + 267 * X ^ 2 + 516 * X ^ 3 + 106 * X ^ 4 + 3 * X ^ 5) * transferPolynomial n 2 +
      (6 * X + 190 * X ^ 2 + 308 * X ^ 3 + 36 * X ^ 4) * transferPolynomial n 3 +
      (4 * X + 174 * X ^ 2 + 556 * X ^ 3 + 174 * X ^ 4 + 6 * X ^ 5) * transferPolynomial n 4 +
      (2 * X + 92 * X ^ 2 + 395 * X ^ 3 + 188 * X ^ 4 + 9 * X ^ 5) * transferPolynomial n 5 +
      (2 * X + 80 * X ^ 2 + 176 * X ^ 3 + 26 * X ^ 4) * transferPolynomial n 6 +
      (8 * X ^ 2 + 138 * X ^ 3 + 104 * X ^ 4 + 6 * X ^ 5) * transferPolynomial n 7 +
      (4 * X ^ 2 + 102 * X ^ 3 + 98 * X ^ 4 + 6 * X ^ 5) * transferPolynomial n 8 +
      (X ^ 2 + 33 * X ^ 3 + 42 * X ^ 4 + 3 * X ^ 5) * transferPolynomial n 9 := by
  change transferPolynomial ((n + 1) + 3) 0 = _
  rw [observed_3 (n + 1)]
  simp only [transferPolynomial, transferStep, Matrix.cons_val]
  all_goals ring

private theorem observed_5 (n : ℕ) :
    transferPolynomial (n + 5) 0 =
      (1 + 79 * X + 901 * X ^ 2 + 1252 * X ^ 3 + 259 * X ^ 4 + 8 * X ^ 5) * transferPolynomial n 0 +
      (14 * X + 602 * X ^ 2 + 2264 * X ^ 3 + 1008 * X ^ 4 + 62 * X ^ 5) * transferPolynomial n 1 +
      (8 * X + 449 * X ^ 2 + 2589 * X ^ 3 + 1792 * X ^ 4 + 223 * X ^ 5 + 5 * X ^ 6) * transferPolynomial n 2 +
      (6 * X + 326 * X ^ 2 + 1714 * X ^ 3 + 928 * X ^ 4 + 62 * X ^ 5) * transferPolynomial n 3 +
      (4 * X + 266 * X ^ 2 + 2188 * X ^ 3 + 2278 * X ^ 4 + 384 * X ^ 5 + 10 * X ^ 6) * transferPolynomial n 4 +
      (2 * X + 138 * X ^ 2 + 1323 * X ^ 3 + 1922 * X ^ 4 + 447 * X ^ 5 + 15 * X ^ 6) * transferPolynomial n 5 +
      (2 * X + 126 * X ^ 2 + 852 * X ^ 3 + 574 * X ^ 4 + 46 * X ^ 5) * transferPolynomial n 6 +
      (8 * X ^ 2 + 302 * X ^ 3 + 856 * X ^ 4 + 260 * X ^ 5 + 10 * X ^ 6) * transferPolynomial n 7 +
      (4 * X ^ 2 + 192 * X ^ 3 + 724 * X ^ 4 + 250 * X ^ 5 + 10 * X ^ 6) * transferPolynomial n 8 +
      (X ^ 2 + 56 * X ^ 3 + 274 * X ^ 4 + 112 * X ^ 5 + 5 * X ^ 6) * transferPolynomial n 9 := by
  change transferPolynomial ((n + 1) + 4) 0 = _
  rw [observed_4 (n + 1)]
  simp only [transferPolynomial, transferStep, Matrix.cons_val]
  all_goals ring

private theorem observed_6 (n : ℕ) :
    transferPolynomial (n + 6) 0 =
      (1 + 102 * X + 2031 * X ^ 2 + 7006 * X ^ 3 + 4311 * X ^ 4 + 552 * X ^ 5 + 13 * X ^ 6) * transferPolynomial n 0 +
      (14 * X + 922 * X ^ 2 + 8108 * X ^ 3 + 10478 * X ^ 4 + 2490 * X ^ 5 + 104 * X ^ 6) * transferPolynomial n 1 +
      (8 * X + 633 * X ^ 2 + 7736 * X ^ 3 + 14313 * X ^ 4 + 5189 * X ^ 5 + 446 * X ^ 6 + 8 * X ^ 7) * transferPolynomial n 2 +
      (6 * X + 464 * X ^ 2 + 5360 * X ^ 3 + 8702 * X ^ 4 + 2350 * X ^ 5 + 104 * X ^ 6) * transferPolynomial n 3 +
      (4 * X + 358 * X ^ 2 + 5610 * X ^ 3 + 14628 * X ^ 4 + 7308 * X ^ 5 + 792 * X ^ 6 + 16 * X ^ 7) * transferPolynomial n 4 +
      (2 * X + 184 * X ^ 2 + 3149 * X ^ 3 + 10311 * X ^ 4 + 6896 * X ^ 5 + 968 * X ^ 6 + 24 * X ^ 7) * transferPolynomial n 5 +
      (2 * X + 172 * X ^ 2 + 2404 * X ^ 3 + 4768 * X ^ 4 + 1526 * X ^ 5 + 78 * X ^ 6) * transferPolynomial n 6 +
      (8 * X ^ 2 + 484 * X ^ 3 + 3516 * X ^ 4 + 3432 * X ^ 5 + 580 * X ^ 6 + 16 * X ^ 7) * transferPolynomial n 7 +
      (4 * X ^ 2 + 284 * X ^ 3 + 2654 * X ^ 4 + 3078 * X ^ 5 + 564 * X ^ 6 + 16 * X ^ 7) * transferPolynomial n 8 +
      (X ^ 2 + 79 * X ^ 3 + 901 * X ^ 4 + 1252 * X ^ 5 + 259 * X ^ 6 + 8 * X ^ 7) * transferPolynomial n 9 := by
  change transferPolynomial ((n + 1) + 5) 0 = _
  rw [observed_5 (n + 1)]
  simp only [transferPolynomial, transferStep, Matrix.cons_val]
  all_goals ring

private theorem observed_7 (n : ℕ) :
    transferPolynomial (n + 7) 0 =
      (1 + 125 * X + 3688 * X ^ 2 + 24881 * X ^ 3 + 36108 * X ^ 4 + 12542 * X ^ 5 + 1115 * X ^ 6 + 21 * X ^ 7) * transferPolynomial n 0 +
      (14 * X + 1244 * X ^ 2 + 20016 * X ^ 3 + 59462 * X ^ 4 + 37380 * X ^ 5 + 5594 * X ^ 6 + 172 * X ^ 7) * transferPolynomial n 1 +
      (8 * X + 817 * X ^ 2 + 16823 * X ^ 3 + 67846 * X ^ 4 + 58948 * X ^ 5 + 13431 * X ^ 6 + 862 * X ^ 7 + 13 * X ^ 8) * transferPolynomial n 2 +
      (6 * X + 602 * X ^ 2 + 11934 * X ^ 3 + 44416 * X ^ 4 + 32680 * X ^ 5 + 5356 * X ^ 6 + 172 * X ^ 7) * transferPolynomial n 3 +
      (4 * X + 450 * X ^ 2 + 11092 * X ^ 3 + 58720 * X ^ 4 + 68760 * X ^ 5 + 20250 * X ^ 6 + 1562 * X ^ 7 + 26 * X ^ 8) * transferPolynomial n 4 +
      (2 * X + 230 * X ^ 2 + 6005 * X ^ 3 + 36878 * X ^ 4 + 54840 * X ^ 5 + 20662 * X ^ 6 + 1976 * X ^ 7 + 39 * X ^ 8) * transferPolynomial n 5 +
      (2 * X + 218 * X ^ 2 + 4984 * X ^ 3 + 22120 * X ^ 4 + 19100 * X ^ 5 + 3594 * X ^ 6 + 130 * X ^ 7) * transferPolynomial n 6 +
      (8 * X ^ 2 + 668 * X ^ 3 + 9422 * X ^ 4 + 22714 * X ^ 5 + 10972 * X ^ 6 + 1208 * X ^ 7 + 26 * X ^ 8) * transferPolynomial n 7 +
      (4 * X ^ 2 + 376 * X ^ 3 + 6466 * X ^ 4 + 18780 * X ^ 5 + 10148 * X ^ 6 + 1182 * X ^ 7 + 26 * X ^ 8) * transferPolynomial n 8 +
      (X ^ 2 + 102 * X ^ 3 + 2031 * X ^ 4 + 7006 * X ^ 5 + 4311 * X ^ 6 + 552 * X ^ 7 + 13 * X ^ 8) * transferPolynomial n 9 := by
  change transferPolynomial ((n + 1) + 6) 0 = _
  rw [observed_6 (n + 1)]
  simp only [transferPolynomial, transferStep, Matrix.cons_val]
  all_goals ring

private theorem observed_8 (n : ℕ) :
    transferPolynomial (n + 8) 0 =
      (1 + 148 * X + 5874 * X ^ 2 + 65408 * X ^ 3 + 188297 * X ^ 4 + 144978 * X ^ 5 + 32682 * X ^ 6 + 2170 * X ^ 7 + 34 * X ^ 8) * transferPolynomial n 0 +
      (14 * X + 1566 * X ^ 2 + 39022 * X ^ 3 + 222676 * X ^ 4 + 305334 * X ^ 5 + 113154 * X ^ 6 + 11788 * X ^ 7 + 282 * X ^ 8) * transferPolynomial n 1 +
      (8 * X + 1001 * X ^ 2 + 30104 * X ^ 3 + 221802 * X ^ 4 + 400247 * X ^ 5 + 202082 * X ^ 6 + 32158 * X ^ 7 + 1624 * X ^ 8 + 21 * X ^ 9) * transferPolynomial n 2 +
      (6 * X + 740 * X ^ 2 + 21648 * X ^ 3 + 151082 * X ^ 4 + 245708 * X ^ 5 + 102114 * X ^ 6 + 11392 * X ^ 7 + 282 * X ^ 8) * transferPolynomial n 3 +
      (4 * X + 542 * X ^ 2 + 18686 * X ^ 3 + 170316 * X ^ 4 + 398434 * X ^ 5 + 259072 * X ^ 6 + 50864 * X ^ 7 + 2986 * X ^ 8 + 42 * X ^ 9) * transferPolynomial n 4 +
      (2 * X + 276 * X ^ 2 + 9917 * X ^ 3 + 99791 * X ^ 4 + 279863 * X ^ 5 + 226879 * X ^ 6 + 54952 * X ^ 7 + 3874 * X ^ 8 + 63 * X ^ 9) * transferPolynomial n 5 +
      (2 * X + 264 * X ^ 2 + 8620 * X ^ 3 + 69778 * X ^ 4 + 131678 * X ^ 5 + 62464 * X ^ 6 + 7824 * X ^ 7 + 214 * X ^ 8) * transferPolynomial n 6 +
      (8 * X ^ 2 + 852 * X ^ 3 + 19310 * X ^ 4 + 94178 * X ^ 5 + 104896 * X ^ 6 + 30440 * X ^ 7 + 2402 * X ^ 8 + 42 * X ^ 9) * transferPolynomial n 7 +
      (4 * X ^ 2 + 468 * X ^ 3 + 12360 * X ^ 4 + 71882 * X ^ 5 + 91316 * X ^ 6 + 28678 * X ^ 7 + 2360 * X ^ 8 + 42 * X ^ 9) * transferPolynomial n 8 +
      (X ^ 2 + 125 * X ^ 3 + 3688 * X ^ 4 + 24881 * X ^ 5 + 36108 * X ^ 6 + 12542 * X ^ 7 + 1115 * X ^ 8 + 21 * X ^ 9) * transferPolynomial n 9 := by
  change transferPolynomial ((n + 1) + 7) 0 = _
  rw [observed_7 (n + 1)]
  simp only [transferPolynomial, transferStep, Matrix.cons_val]
  all_goals ring

private theorem observed_9 (n : ℕ) :
    transferPolynomial (n + 9) 0 =
      (1 + 171 * X + 8589 * X ^ 2 + 140408 * X ^ 3 + 698183 * X ^ 4 + 1038856 * X ^ 5 + 492896 * X ^ 6 + 78798 * X ^ 7 + 4110 * X ^ 8 + 55 * X ^ 9) * transferPolynomial n 0 +
      (14 * X + 1888 * X ^ 2 + 65396 * X ^ 3 + 622052 * X ^ 4 + 1620006 * X ^ 5 + 1246432 * X ^ 6 + 306138 * X ^ 7 + 23736 * X ^ 8 + 460 * X ^ 9) * transferPolynomial n 1 +
      (8 * X + 1185 * X ^ 2 + 47615 * X ^ 3 + 558783 * X ^ 4 + 1848811 * X ^ 5 + 1836086 * X ^ 6 + 611290 * X ^ 7 + 72756 * X ^ 8 + 3001 * X ^ 9 + 34 * X ^ 10) * transferPolynomial n 2 +
      (6 * X + 878 * X ^ 2 + 34534 * X ^ 3 + 389742 * X ^ 4 + 1201720 * X ^ 5 + 1052606 * X ^ 6 + 282146 * X ^ 7 + 23084 * X ^ 8 + 460 * X ^ 9) * transferPolynomial n 3 +
      (4 * X + 634 * X ^ 2 + 28396 * X ^ 3 + 394052 * X ^ 4 + 1622098 * X ^ 5 + 2035876 * X ^ 6 + 840248 * X ^ 7 + 119196 * X ^ 8 + 5578 * X ^ 9 + 68 * X ^ 10) * transferPolynomial n 4 +
      (2 * X + 322 * X ^ 2 + 14887 * X ^ 3 + 221416 * X ^ 4 + 1041235 * X ^ 5 + 1573675 * X ^ 6 + 790572 * X ^ 7 + 134505 * X ^ 8 + 7377 * X ^ 9 + 102 * X ^ 10) * transferPolynomial n 5 +
      (2 * X + 310 * X ^ 2 + 13314 * X ^ 3 + 169838 * X ^ 4 + 599270 * X ^ 5 + 595290 * X ^ 6 + 178518 * X ^ 7 + 16128 * X ^ 8 + 350 * X ^ 9) * transferPolynomial n 6 +
      (8 * X ^ 2 + 1036 * X ^ 3 + 33396 * X ^ 4 + 281898 * X ^ 5 + 622302 * X ^ 6 + 392070 * X ^ 7 + 76756 * X ^ 8 + 4622 * X ^ 9 + 68 * X ^ 10) * transferPolynomial n 7 +
      (4 * X ^ 2 + 560 * X ^ 3 + 20368 * X ^ 4 + 200594 * X ^ 5 + 508272 * X ^ 6 + 352420 * X ^ 7 + 73188 * X ^ 8 + 4554 * X ^ 9 + 68 * X ^ 10) * transferPolynomial n 8 +
      (X ^ 2 + 148 * X ^ 3 + 5874 * X ^ 4 + 65408 * X ^ 5 + 188297 * X ^ 6 + 144978 * X ^ 7 + 32682 * X ^ 8 + 2170 * X ^ 9 + 34 * X ^ 10) * transferPolynomial n 9 := by
  change transferPolynomial ((n + 1) + 8) 0 = _
  rw [observed_8 (n + 1)]
  simp only [transferPolynomial, transferStep, Matrix.cons_val]
  all_goals ring

private theorem observed_10 (n : ℕ) :
    transferPolynomial (n + 10) 0 =
      (1 + 194 * X + 11833 * X ^ 2 + 262008 * X ^ 3 + 2019426 * X ^ 4 + 5205856 * X ^ 5 + 4614270 * X ^ 6 + 1489122 * X ^ 7 + 179400 * X ^ 8 + 7626 * X ^ 9 + 89 * X ^ 10) * transferPolynomial n 0 +
      (14 * X + 2210 * X ^ 2 + 99174 * X ^ 3 + 1410822 * X ^ 4 + 6238602 * X ^ 5 + 8863912 * X ^ 6 + 4340410 * X ^ 7 + 763610 * X ^ 8 + 46214 * X ^ 9 + 748 * X ^ 10) * transferPolynomial n 1 +
      (8 * X + 1369 * X ^ 2 + 69358 * X ^ 3 + 1172383 * X ^ 4 + 6382535 * X ^ 5 + 11326720 * X ^ 6 + 7085842 * X ^ 7 + 1688473 * X ^ 8 + 157655 * X ^ 9 + 5462 * X ^ 10 + 55 * X ^ 11) * transferPolynomial n 2 +
      (6 * X + 1016 * X ^ 2 + 50594 * X ^ 3 + 830262 * X ^ 4 + 4295952 * X ^ 5 + 6993022 * X ^ 6 + 3788604 * X ^ 7 + 714214 * X ^ 8 + 45148 * X ^ 9 + 748 * X ^ 10) * transferPolynomial n 3 +
      (4 * X + 726 * X ^ 2 + 40222 * X ^ 3 + 777818 * X ^ 4 + 5077826 * X ^ 5 + 11101064 * X ^ 6 + 8542476 * X ^ 7 + 2447112 * X ^ 8 + 265274 * X ^ 9 + 10238 * X ^ 10 + 110 * X ^ 11) * transferPolynomial n 4 +
      (2 * X + 368 * X ^ 2 + 20915 * X ^ 3 + 425701 * X ^ 4 + 3064630 * X ^ 5 + 7781554 * X ^ 6 + 7141666 * X ^ 7 + 2435768 * X ^ 8 + 309732 * X ^ 9 + 13744 * X ^ 10 + 165 * X ^ 11) * transferPolynomial n 5 +
      (2 * X + 356 * X ^ 2 + 19066 * X ^ 3 + 346212 * X ^ 4 + 2018418 * X ^ 5 + 3697718 * X ^ 6 + 2232224 * X ^ 7 + 463734 * X ^ 8 + 31956 * X ^ 9 + 570 * X ^ 10) * transferPolynomial n 6 +
      (8 * X ^ 2 + 1220 * X ^ 3 + 51712 * X ^ 4 + 670558 * X ^ 5 + 2598086 * X ^ 6 + 3130318 * X ^ 7 + 1267938 * X ^ 8 + 180680 * X ^ 9 + 8680 * X ^ 10 + 110 * X ^ 11) * transferPolynomial n 7 +
      (4 * X ^ 2 + 652 * X ^ 3 + 30492 * X ^ 4 + 450654 * X ^ 5 + 1995636 * X ^ 6 + 2673002 * X ^ 7 + 1164310 * X ^ 8 + 173724 * X ^ 9 + 8570 * X ^ 10 + 110 * X ^ 11) * transferPolynomial n 8 +
      (X ^ 2 + 171 * X ^ 3 + 8589 * X ^ 4 + 140408 * X ^ 5 + 698183 * X ^ 6 + 1038856 * X ^ 7 + 492896 * X ^ 8 + 78798 * X ^ 9 + 4110 * X ^ 10 + 55 * X ^ 11) * transferPolynomial n 9 := by
  change transferPolynomial ((n + 1) + 9) 0 = _
  rw [observed_9 (n + 1)]
  simp only [transferPolynomial, transferStep, Matrix.cons_val]
  all_goals ring

theorem ladder_rows : Ladder.Rows packingPolynomial where
  init0 := by
    rw [packingPolynomial_eq_transfer]
    rfl
  init1 := by
    rw [packingPolynomial_eq_transfer]
    change transferPolynomial (0 + 1) 0 = _
    rw [observed_1 0]
    simp only [transferPolynomial, Matrix.cons_val]
    all_goals ring
  init2 := by
    rw [packingPolynomial_eq_transfer]
    change transferPolynomial (0 + 2) 0 = _
    rw [observed_2 0]
    simp only [transferPolynomial, Matrix.cons_val]
    all_goals ring
  init3 := by
    rw [packingPolynomial_eq_transfer]
    change transferPolynomial (0 + 3) 0 = _
    rw [observed_3 0]
    simp only [transferPolynomial, Matrix.cons_val]
    all_goals ring
  init4 := by
    rw [packingPolynomial_eq_transfer]
    change transferPolynomial (0 + 4) 0 = _
    rw [observed_4 0]
    simp only [transferPolynomial, Matrix.cons_val]
    all_goals ring
  init5 := by
    rw [packingPolynomial_eq_transfer]
    change transferPolynomial (0 + 5) 0 = _
    rw [observed_5 0]
    simp only [transferPolynomial, Matrix.cons_val]
    all_goals ring
  init6 := by
    rw [packingPolynomial_eq_transfer]
    change transferPolynomial (0 + 6) 0 = _
    rw [observed_6 0]
    simp only [transferPolynomial, Matrix.cons_val]
    all_goals ring
  init7 := by
    rw [packingPolynomial_eq_transfer]
    change transferPolynomial (0 + 7) 0 = _
    rw [observed_7 0]
    simp only [transferPolynomial, Matrix.cons_val]
    all_goals ring
  init8 := by
    rw [packingPolynomial_eq_transfer]
    change transferPolynomial (0 + 8) 0 = _
    rw [observed_8 0]
    simp only [transferPolynomial, Matrix.cons_val]
    all_goals ring
  init9 := by
    rw [packingPolynomial_eq_transfer]
    change transferPolynomial (0 + 9) 0 = _
    rw [observed_9 0]
    simp only [transferPolynomial, Matrix.cons_val]
    all_goals ring
  recur n := by
    simp only [packingPolynomial_eq_transfer, observed_2 n, observed_3 n, observed_4 n, observed_5 n, observed_6 n, observed_7 n, observed_8 n, observed_9 n, observed_10 n]
    all_goals ring

end LadderThree
