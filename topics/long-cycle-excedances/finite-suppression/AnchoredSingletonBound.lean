import NormalizedColorBounds
import BinomialColorLoad
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances.ColorAnchor
open Finset

private theorem anchored_load_mass {p a i j : ℕ} (hp : 0<p) (hj : j ≤ p) (hi : i ≤ a) :
    (a.choose i:ℝ)*(j:ℝ)^i*((p-j:ℕ):ℝ)^(a-i) =
      (p:ℝ)^a*colorLoad a i ((j:ℝ)/p) := by
  have P : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have sub : 1-(j:ℝ)/p = ((p-j:ℕ):ℝ)/p := by rw [Nat.cast_sub hj,sub_div,div_self P]
  rw [colorLoad,sub,div_pow,div_pow, show (p:ℝ)^a=(p:ℝ)^i*(p:ℝ)^(a-i) by
    rw [←pow_add,Nat.add_sub_of_le hi]]
  field_simp

/-- A failed load on the singleton orbit of the color of the distinguished
label contributes to rejection. The other labels supply a binomial sample. -/
theorem anchored_singleton_acceptance_upper {a p k : ℕ} (hp : 0<p) (hk : 2≤k) :
    realCount (a+1) p k/(p:ℝ)^(a+1) ≤
      1 - (∑ i ∈ (range (a+1)).filter (· < k-1), colorLoad a i (1/(p:ℝ)))/(p:ℝ) := by
  classical
  let R := range (a+1)
  let J := Icc 1 p
  let B (i j : ℕ) := colorLoad a i ((j:ℝ)/p)
  let M (i : ℕ) := ∑ j ∈ J, B i j
  have P : (0:ℝ)<p := by exact_mod_cast hp
  have mass (j : ℕ) : ∑ i ∈ R, B i j = 1 := by
    simpa [R,B] using color_load_tilt a ((j:ℝ)/p) 1
  have total : ∑ i ∈ R, M i = (p:ℝ) := by
    dsimp only [M]
    rw [sum_comm]
    simp [mass,J]
  have positive (i j : ℕ) (hj : j∈J) : 0 ≤ B i j :=
    color_load_nonneg _ _ (by positivity) ((div_le_one P).mpr (by exact_mod_cast (mem_Icc.mp hj).2))
  have miss (i : ℕ) : colorLoad a i (1/(p:ℝ)) ≤ M i := by
    have z := single_le_sum (fun j hj => positive i j hj) (mem_Icc.mpr ⟨le_rfl,hp⟩ : 1∈J)
    simpa [B,M] using z
  have hi_sum : realCount (a+1) p k ≤
      (p:ℝ)^a*∑ i ∈ R.filter (k-1 ≤ ·), M i := by
    rw [realCount_recurrence (a+1) p k hk (by omega)]
    rw [mul_sum]
    have reindex : (∑ m ∈ Icc k (a+1), (p:ℝ)^a*M (m-1)) =
        ∑ i ∈ R.filter (k-1 ≤ ·), (p:ℝ)^a*M i := by
      apply sum_bij (fun m _ => m-1)
      · intro m hm
        have bounds := mem_Icc.mp hm
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
      · intro m hm z hz eq
        have h := mem_Icc.mp hm
        have h' := mem_Icc.mp hz
        omega
      · intro i hi
        obtain ⟨hiR,hil⟩ := mem_filter.mp hi
        have hin := mem_range.mp hiR
        exact ⟨i+1,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
      · intro m _
        rfl
    rw [←reindex]
    apply sum_le_sum
    intro m hm
    obtain ⟨mk,ma⟩ := mem_Icc.mp hm
    have mi : m-1≤a := by omega
    have rem : a+1-m = a-(m-1) := by omega
    have sizes : range (p+1) = insert 0 J := by ext j; simp [J]; omega
    rw [sizes,sum_insert (by simp [J]),Nat.cast_zero,zero_pow (by omega : m-1≠0),zero_mul,zero_add]
    simp only [Nat.add_sub_cancel]
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro j hj
    calc
      _ ≤ (a.choose (m-1):ℝ)*((j:ℝ)^(m-1)*((p-j:ℕ):ℝ)^(a+1-m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (realCount_bounds _ _ _).2 (by positivity)) (by positivity)
      _ = _ := by rw [rem,←mul_assoc,anchored_load_mass hp (mem_Icc.mp hj).2 mi]
  have split : (∑ i ∈ R.filter (k-1 ≤ ·), M i) +
      (∑ i ∈ R.filter (· < k-1), M i) = p := by
    rw [←total]
    simpa only [not_le] using sum_filter_add_sum_filter_not R (k-1 ≤ ·) M
  have deficit := sum_le_sum (fun i (_ : i ∈ R.filter (· < k-1)) => miss i)
  apply (div_le_iff₀ (pow_pos P _)).mpr
  rw [pow_succ]
  have scale := mul_le_mul_of_nonneg_left (show (∑ i ∈ R.filter (k-1 ≤ ·), M i) ≤
      p-(∑ i ∈ R.filter (· < k-1), colorLoad a i (1/(p:ℝ))) by linarith only [split,deficit])
    (pow_nonneg P.le a)
  apply hi_sum.trans (scale.trans_eq ?_)
  dsimp only [R]
  field_simp

#print axioms anchored_singleton_acceptance_upper
end OpenMathResearch.LongCycleExcedances.ColorAnchor
