import NeighborConvolution

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset

theorem cycle_conv_twice_atom (a b : ℕ → ℝ) {j n : ℕ} (hj : j ≤ n) (x : ℝ) :
    cycleConv a (cycleConv b (cycleAtom j x)) n = cycleConv a b (n-j)*x := by
  simp only [cycleConv,sum_mul]
  calc
    _ = ∑ i ∈ range (n-j+1), (a i*b (n-j-i))*x := by
      have sub : range (n-j+1) ⊆ range (n+1) := range_mono (by omega)
      let f (i : ℕ) := a i * cycleConv b (cycleAtom j x) (n-i)
      change (∑ i ∈ range (n+1), f i) = _
      rw [←sum_subset sub (fun i hir hi => by
        have hin := mem_range.mp hir
        have hout : n-j+1 ≤ i := by simpa only [mem_range,not_lt] using hi
        have h : ¬j≤n-i := by omega
        simp only [f,cycle_conv_atom,if_neg h,mul_zero])]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      simp only [f,cycle_conv_atom,if_pos (show j≤n-i by omega),show n-i-j=n-j-i by omega]
      ring
    _ = _ := rfl

/-- Through the first four-cycle successor, the only losses from advancing
the lower cycle cutoff are the one- and two-companion boundary coefficients. -/
theorem projected_pointed_cycle_row {n k : ℕ} (hk : 0<k) (hkn : k ≤ n) (h4 : n<4*k)
    (M B G : ℕ → ℝ) (u v : ℝ)
    (rows : ∀ m ∈ ({n,n+1} : Finset ℕ),
      G m = cycleRestrict k M m + cycleConv B (cycleRestrict k M) m +
        cycleConv B (cycleConv B (cycleRestrict k M)) m/2 +
        cycleAtom (4*k) (M k*(B k)^3/6) m) :
    let D := cycleRestrict k (cycleShift u v M)
    cycleShift u v G n = D n + cycleConv B D n + cycleConv B (cycleConv B D) n/2 -
      v*M k*(B (n+1-k)+cycleConv B B (n+1-k)/2) -
      (if n+1=4*k then v*(M k*(B k)^3/6) else 0) := by
  let A := cycleRestrict k M
  let D := cycleRestrict k (cycleShift u v M)
  let b := cycleAtom (k-1) (v*M k)
  have ha : A 0=0 := by simp [A,cycleRestrict,hk.not_ge]
  have split : cycleShift u v A = fun i => D i-b i := funext (cycle_shift_restrict hk M u v)
  have one (i : ℕ) : cycleShift u v (cycleConv B A) i = cycleConv B D i-cycleConv B b i := by
    rw [cycle_conv_shift B A ha,split,cycle_conv_sub]
  have twice : cycleShift u v (cycleConv B (cycleConv B A)) n =
      cycleConv B (cycleConv B D) n-cycleConv B (cycleConv B b) n := by
    rw [cycle_conv_shift B _ (cycle_conv_zero B A ha),show cycleShift u v (cycleConv B A) =
      (fun i => cycleConv B D i-cycleConv B b i) from funext one,cycle_conv_sub]
  have idn : n-(k-1)=n+1-k := by omega
  have hbn : b n=0 := by simp [b,cycleAtom,show n ≠ k-1 by omega]
  have h₁ : cycleConv B b n=B (n+1-k)*(v*M k) := by
    change cycleConv B (cycleAtom (k-1) (v*M k)) n = _
    rw [cycle_conv_atom,if_pos (by omega),idn]
  have h₂ : cycleConv B (cycleConv B b) n=cycleConv B B (n+1-k)*(v*M k) := by
    change cycleConv B (cycleConv B (cycleAtom (k-1) (v*M k))) n = _
    rw [cycle_conv_twice_atom B B (by omega),idn]
  have h₀ := congrFun split n
  have h₃ := one n
  rw [hbn,sub_zero] at h₀
  rw [h₁] at h₃
  rw [h₂] at twice
  dsimp only
  change cycleShift u v G n = D n + _
    + _ - _ - _
  rw [cycleShift,rows n (by simp),rows (n+1) (by simp)]
  change u*(A n + _ + _ + _) - v*(A (n+1) + _ + _ + _) = _
  simp only [cycleAtom,if_neg (show n ≠ 4*k by omega)]
  dsimp only [cycleShift] at h₀ h₃ twice
  split_ifs <;> linarith only [h₀,h₃,twice]

#print axioms projected_pointed_cycle_row
end OpenMathResearch.LongCycleExcedances
