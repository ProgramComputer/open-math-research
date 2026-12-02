import GridCoverage
import CheckedEndpoints
namespace OpenMathResearch.FiniteIncrement
private theorem atRank1 (n : Nat) (lo : 251 ≤ n) (hi : n ≤ 999)
    (_mesh : 4 ≤ n) : Covers n 1 := by
  by_cases until293 : n ≤ 293
  · exact covered_interval block_251_1 block_251_1_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 251 ≤ n; omega) (by change n ≤ 293; omega)
  by_cases until399 : n ≤ 399
  · exact covered_interval block_294_1 block_294_1_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 294 ≤ n; omega) (by change n ≤ 399; omega)
  by_cases until522 : n ≤ 522
  · exact covered_interval block_400_1 block_400_1_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 400 ≤ n; omega) (by change n ≤ 522; omega)
  by_cases until661 : n ≤ 661
  · exact covered_interval block_523_1 block_523_1_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 523 ≤ n; omega) (by change n ≤ 661; omega)
  by_cases until816 : n ≤ 816
  · exact covered_interval block_662_1 block_662_1_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 662 ≤ n; omega) (by change n ≤ 816; omega)
  by_cases until987 : n ≤ 987
  · exact covered_interval block_817_1 block_817_1_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 817 ≤ n; omega) (by change n ≤ 987; omega)
  exact covered_interval block_988_1 block_988_1_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 988 ≤ n; omega) (by change n ≤ 999; omega)
private theorem atRank2 (n : Nat) (lo : 251 ≤ n) (hi : n ≤ 999)
    (_mesh : 16 ≤ n) : Covers n 2 := by
  by_cases until293 : n ≤ 293
  · exact covered_interval block_251_2 block_251_2_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 251 ≤ n; omega) (by change n ≤ 293; omega)
  by_cases until399 : n ≤ 399
  · exact covered_interval block_294_2 block_294_2_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 294 ≤ n; omega) (by change n ≤ 399; omega)
  by_cases until522 : n ≤ 522
  · exact covered_interval block_400_2 block_400_2_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 400 ≤ n; omega) (by change n ≤ 522; omega)
  by_cases until661 : n ≤ 661
  · exact covered_interval block_523_2 block_523_2_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 523 ≤ n; omega) (by change n ≤ 661; omega)
  by_cases until816 : n ≤ 816
  · exact covered_interval block_662_2 block_662_2_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 662 ≤ n; omega) (by change n ≤ 816; omega)
  by_cases until987 : n ≤ 987
  · exact covered_interval block_817_2 block_817_2_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 817 ≤ n; omega) (by change n ≤ 987; omega)
  exact covered_interval block_988_2 block_988_2_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 988 ≤ n; omega) (by change n ≤ 999; omega)
private theorem atRank3 (n : Nat) (lo : 251 ≤ n) (hi : n ≤ 999)
    (_mesh : 36 ≤ n) : Covers n 3 := by
  by_cases until293 : n ≤ 293
  · exact covered_interval block_251_3 block_251_3_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 251 ≤ n; omega) (by change n ≤ 293; omega)
  by_cases until399 : n ≤ 399
  · exact covered_interval block_294_3 block_294_3_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 294 ≤ n; omega) (by change n ≤ 399; omega)
  by_cases until522 : n ≤ 522
  · exact covered_interval block_400_3 block_400_3_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 400 ≤ n; omega) (by change n ≤ 522; omega)
  by_cases until661 : n ≤ 661
  · exact covered_interval block_523_3 block_523_3_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 523 ≤ n; omega) (by change n ≤ 661; omega)
  by_cases until816 : n ≤ 816
  · exact covered_interval block_662_3 block_662_3_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 662 ≤ n; omega) (by change n ≤ 816; omega)
  by_cases until987 : n ≤ 987
  · exact covered_interval block_817_3 block_817_3_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 817 ≤ n; omega) (by change n ≤ 987; omega)
  exact covered_interval block_988_3 block_988_3_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 988 ≤ n; omega) (by change n ≤ 999; omega)
private theorem atRank4 (n : Nat) (lo : 251 ≤ n) (hi : n ≤ 999)
    (_mesh : 64 ≤ n) : Covers n 4 := by
  by_cases until293 : n ≤ 293
  · exact covered_interval block_251_4 block_251_4_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 251 ≤ n; omega) (by change n ≤ 293; omega)
  by_cases until399 : n ≤ 399
  · exact covered_interval block_294_4 block_294_4_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 294 ≤ n; omega) (by change n ≤ 399; omega)
  by_cases until522 : n ≤ 522
  · exact covered_interval block_400_4 block_400_4_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 400 ≤ n; omega) (by change n ≤ 522; omega)
  by_cases until661 : n ≤ 661
  · exact covered_interval block_523_4 block_523_4_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 523 ≤ n; omega) (by change n ≤ 661; omega)
  by_cases until816 : n ≤ 816
  · exact covered_interval block_662_4 block_662_4_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 662 ≤ n; omega) (by change n ≤ 816; omega)
  by_cases until987 : n ≤ 987
  · exact covered_interval block_817_4 block_817_4_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 817 ≤ n; omega) (by change n ≤ 987; omega)
  exact covered_interval block_988_4 block_988_4_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 988 ≤ n; omega) (by change n ≤ 999; omega)
private theorem atRank5 (n : Nat) (lo : 251 ≤ n) (hi : n ≤ 999)
    (_mesh : 100 ≤ n) : Covers n 5 := by
  by_cases until293 : n ≤ 293
  · exact covered_interval block_251_5 block_251_5_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 251 ≤ n; omega) (by change n ≤ 293; omega)
  by_cases until399 : n ≤ 399
  · exact covered_interval block_294_5 block_294_5_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 294 ≤ n; omega) (by change n ≤ 399; omega)
  by_cases until522 : n ≤ 522
  · exact covered_interval block_400_5 block_400_5_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 400 ≤ n; omega) (by change n ≤ 522; omega)
  by_cases until661 : n ≤ 661
  · exact covered_interval block_523_5 block_523_5_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 523 ≤ n; omega) (by change n ≤ 661; omega)
  by_cases until816 : n ≤ 816
  · exact covered_interval block_662_5 block_662_5_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 662 ≤ n; omega) (by change n ≤ 816; omega)
  by_cases until987 : n ≤ 987
  · exact covered_interval block_817_5 block_817_5_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 817 ≤ n; omega) (by change n ≤ 987; omega)
  exact covered_interval block_988_5 block_988_5_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 988 ≤ n; omega) (by change n ≤ 999; omega)
private theorem atRank6 (n : Nat) (lo : 251 ≤ n) (hi : n ≤ 999)
    (_mesh : 144 ≤ n) : Covers n 6 := by
  by_cases until293 : n ≤ 293
  · exact covered_interval block_251_6 block_251_6_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 251 ≤ n; omega) (by change n ≤ 293; omega)
  by_cases until399 : n ≤ 399
  · exact covered_interval block_294_6 block_294_6_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 294 ≤ n; omega) (by change n ≤ 399; omega)
  by_cases until522 : n ≤ 522
  · exact covered_interval block_400_6 block_400_6_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 400 ≤ n; omega) (by change n ≤ 522; omega)
  by_cases until661 : n ≤ 661
  · exact covered_interval block_523_6 block_523_6_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 523 ≤ n; omega) (by change n ≤ 661; omega)
  by_cases until816 : n ≤ 816
  · exact covered_interval block_662_6 block_662_6_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 662 ≤ n; omega) (by change n ≤ 816; omega)
  by_cases until987 : n ≤ 987
  · exact covered_interval block_817_6 block_817_6_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 817 ≤ n; omega) (by change n ≤ 987; omega)
  exact covered_interval block_988_6 block_988_6_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 988 ≤ n; omega) (by change n ≤ 999; omega)
private theorem atRank7 (n : Nat) (lo : 251 ≤ n) (hi : n ≤ 999)
    (_mesh : 196 ≤ n) : Covers n 7 := by
  by_cases until293 : n ≤ 293
  · exact covered_interval block_251_7 block_251_7_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 251 ≤ n; omega) (by change n ≤ 293; omega)
  by_cases until399 : n ≤ 399
  · exact covered_interval block_294_7 block_294_7_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 294 ≤ n; omega) (by change n ≤ 399; omega)
  by_cases until522 : n ≤ 522
  · exact covered_interval block_400_7 block_400_7_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 400 ≤ n; omega) (by change n ≤ 522; omega)
  by_cases until661 : n ≤ 661
  · exact covered_interval block_523_7 block_523_7_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 523 ≤ n; omega) (by change n ≤ 661; omega)
  by_cases until816 : n ≤ 816
  · exact covered_interval block_662_7 block_662_7_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 662 ≤ n; omega) (by change n ≤ 816; omega)
  by_cases until987 : n ≤ 987
  · exact covered_interval block_817_7 block_817_7_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 817 ≤ n; omega) (by change n ≤ 987; omega)
  exact covered_interval block_988_7 block_988_7_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 988 ≤ n; omega) (by change n ≤ 999; omega)
private theorem atRank8 (n : Nat) (lo : 251 ≤ n) (hi : n ≤ 999)
    (_mesh : 256 ≤ n) : Covers n 8 := by
  by_cases until293 : n ≤ 293
  · exact covered_interval block_256_8 block_256_8_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 256 ≤ n; omega) (by change n ≤ 293; omega)
  by_cases until399 : n ≤ 399
  · exact covered_interval block_294_8 block_294_8_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 294 ≤ n; omega) (by change n ≤ 399; omega)
  by_cases until522 : n ≤ 522
  · exact covered_interval block_400_8 block_400_8_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 400 ≤ n; omega) (by change n ≤ 522; omega)
  by_cases until661 : n ≤ 661
  · exact covered_interval block_523_8 block_523_8_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 523 ≤ n; omega) (by change n ≤ 661; omega)
  by_cases until816 : n ≤ 816
  · exact covered_interval block_662_8 block_662_8_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 662 ≤ n; omega) (by change n ≤ 816; omega)
  by_cases until987 : n ≤ 987
  · exact covered_interval block_817_8 block_817_8_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 817 ≤ n; omega) (by change n ≤ 987; omega)
  exact covered_interval block_988_8 block_988_8_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 988 ≤ n; omega) (by change n ≤ 999; omega)
private theorem atRank9 (n : Nat) (lo : 251 ≤ n) (hi : n ≤ 999)
    (_mesh : 324 ≤ n) : Covers n 9 := by
  by_cases until399 : n ≤ 399
  · exact covered_interval block_324_9 block_324_9_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 324 ≤ n; omega) (by change n ≤ 399; omega)
  by_cases until522 : n ≤ 522
  · exact covered_interval block_400_9 block_400_9_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 400 ≤ n; omega) (by change n ≤ 522; omega)
  by_cases until661 : n ≤ 661
  · exact covered_interval block_523_9 block_523_9_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 523 ≤ n; omega) (by change n ≤ 661; omega)
  by_cases until816 : n ≤ 816
  · exact covered_interval block_662_9 block_662_9_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 662 ≤ n; omega) (by change n ≤ 816; omega)
  by_cases until987 : n ≤ 987
  · exact covered_interval block_817_9 block_817_9_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 817 ≤ n; omega) (by change n ≤ 987; omega)
  exact covered_interval block_988_9 block_988_9_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 988 ≤ n; omega) (by change n ≤ 999; omega)
private theorem atRank10 (n : Nat) (lo : 251 ≤ n) (hi : n ≤ 999)
    (_mesh : 400 ≤ n) : Covers n 10 := by
  by_cases until522 : n ≤ 522
  · exact covered_interval block_400_10 block_400_10_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 400 ≤ n; omega) (by change n ≤ 522; omega)
  by_cases until661 : n ≤ 661
  · exact covered_interval block_523_10 block_523_10_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 523 ≤ n; omega) (by change n ≤ 661; omega)
  by_cases until816 : n ≤ 816
  · exact covered_interval block_662_10 block_662_10_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 662 ≤ n; omega) (by change n ≤ 816; omega)
  by_cases until987 : n ≤ 987
  · exact covered_interval block_817_10 block_817_10_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 817 ≤ n; omega) (by change n ≤ 987; omega)
  exact covered_interval block_988_10 block_988_10_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 988 ≤ n; omega) (by change n ≤ 999; omega)
private theorem atRank11 (n : Nat) (lo : 251 ≤ n) (hi : n ≤ 999)
    (_mesh : 484 ≤ n) : Covers n 11 := by
  by_cases until522 : n ≤ 522
  · exact covered_interval block_484_11 block_484_11_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 484 ≤ n; omega) (by change n ≤ 522; omega)
  by_cases until661 : n ≤ 661
  · exact covered_interval block_523_11 block_523_11_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 523 ≤ n; omega) (by change n ≤ 661; omega)
  by_cases until816 : n ≤ 816
  · exact covered_interval block_662_11 block_662_11_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 662 ≤ n; omega) (by change n ≤ 816; omega)
  by_cases until987 : n ≤ 987
  · exact covered_interval block_817_11 block_817_11_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 817 ≤ n; omega) (by change n ≤ 987; omega)
  exact covered_interval block_988_11 block_988_11_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 988 ≤ n; omega) (by change n ≤ 999; omega)
private theorem atRank12 (n : Nat) (lo : 251 ≤ n) (hi : n ≤ 999)
    (_mesh : 576 ≤ n) : Covers n 12 := by
  by_cases until661 : n ≤ 661
  · exact covered_interval block_576_12 block_576_12_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 576 ≤ n; omega) (by change n ≤ 661; omega)
  by_cases until816 : n ≤ 816
  · exact covered_interval block_662_12 block_662_12_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 662 ≤ n; omega) (by change n ≤ 816; omega)
  by_cases until987 : n ≤ 987
  · exact covered_interval block_817_12 block_817_12_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 817 ≤ n; omega) (by change n ≤ 987; omega)
  exact covered_interval block_988_12 block_988_12_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 988 ≤ n; omega) (by change n ≤ 999; omega)
private theorem atRank13 (n : Nat) (lo : 251 ≤ n) (hi : n ≤ 999)
    (_mesh : 676 ≤ n) : Covers n 13 := by
  by_cases until816 : n ≤ 816
  · exact covered_interval block_676_13 block_676_13_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 676 ≤ n; omega) (by change n ≤ 816; omega)
  by_cases until987 : n ≤ 987
  · exact covered_interval block_817_13 block_817_13_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 817 ≤ n; omega) (by change n ≤ 987; omega)
  exact covered_interval block_988_13 block_988_13_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 988 ≤ n; omega) (by change n ≤ 999; omega)
private theorem atRank14 (n : Nat) (lo : 251 ≤ n) (hi : n ≤ 999)
    (_mesh : 784 ≤ n) : Covers n 14 := by
  by_cases until816 : n ≤ 816
  · exact covered_interval block_784_14 block_784_14_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 784 ≤ n; omega) (by change n ≤ 816; omega)
  by_cases until987 : n ≤ 987
  · exact covered_interval block_817_14 block_817_14_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 817 ≤ n; omega) (by change n ≤ 987; omega)
  exact covered_interval block_988_14 block_988_14_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 988 ≤ n; omega) (by change n ≤ 999; omega)
private theorem atRank15 (n : Nat) (lo : 251 ≤ n) (hi : n ≤ 999)
    (_mesh : 900 ≤ n) : Covers n 15 := by
  by_cases until987 : n ≤ 987
  · exact covered_interval block_900_15 block_900_15_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 900 ≤ n; omega) (by change n ≤ 987; omega)
  exact covered_interval block_988_15 block_988_15_checked (by decide +kernel) (by decide +kernel) rfl
      (by change 988 ≤ n; omega) (by change n ≤ 999; omega)
theorem checked_block_exists {n p : Nat} (lo : 251 ≤ n) (hi : n ≤ 999)
    (positive : 0 < p) (mesh : 4*p^2 ≤ n) : Covers n p := by
  have small : p ≤ 15 := by
    by_contra! h
    have sq := Nat.pow_le_pow_left (show 16 ≤ p by omega) 2
    omega
  by_cases eq1 : p = 1
  · subst p; exact atRank1 n lo hi mesh
  by_cases eq2 : p = 2
  · subst p; exact atRank2 n lo hi mesh
  by_cases eq3 : p = 3
  · subst p; exact atRank3 n lo hi mesh
  by_cases eq4 : p = 4
  · subst p; exact atRank4 n lo hi mesh
  by_cases eq5 : p = 5
  · subst p; exact atRank5 n lo hi mesh
  by_cases eq6 : p = 6
  · subst p; exact atRank6 n lo hi mesh
  by_cases eq7 : p = 7
  · subst p; exact atRank7 n lo hi mesh
  by_cases eq8 : p = 8
  · subst p; exact atRank8 n lo hi mesh
  by_cases eq9 : p = 9
  · subst p; exact atRank9 n lo hi mesh
  by_cases eq10 : p = 10
  · subst p; exact atRank10 n lo hi mesh
  by_cases eq11 : p = 11
  · subst p; exact atRank11 n lo hi mesh
  by_cases eq12 : p = 12
  · subst p; exact atRank12 n lo hi mesh
  by_cases eq13 : p = 13
  · subst p; exact atRank13 n lo hi mesh
  by_cases eq14 : p = 14
  · subst p; exact atRank14 n lo hi mesh
  by_cases eq15 : p = 15
  · subst p; exact atRank15 n lo hi mesh
  omega
#print axioms checked_block_exists
end OpenMathResearch.FiniteIncrement
