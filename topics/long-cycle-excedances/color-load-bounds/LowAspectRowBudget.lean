import LowAspectIncrementBudget

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real

/-- The projected near-mesh increment and its sharper central value, with
the actual integer sizes, cutoff, mesh radius and join rank. -/
theorem low_aspect_row_budgets_of_size (sharp : Bool) {n k p q : ℕ} (hn : (if sharp then 3300 else 1000) ≤ n) (hN : n ≤ 10000)
    (hl : 2*k ≤ n) (hu : n ≤ 4*k) (hp : 4*p^2 ≤ n)
    (hq : q ≤ ⌊(7/20:ℝ)*sqrt n⌋₊+1) :
    let B := (p:ℝ)/((n:ℝ)+1)+(57/100)/sqrt (k:ℝ)+1/1000000
    let D := 1+(8/3:ℝ)*((k:ℝ)*q/n)
    B*D < (if sharp then 67/100 else 72/100)*(99/100) ∧
      (p ≤ ⌊(7/20:ℝ)*sqrt n⌋₊ → q ≤ ⌊(7/20:ℝ)*sqrt n⌋₊ →
        B*D < (if sharp then 57/100 else 59/100)*(99/100)) := by
  let v := sqrt (n:ℝ)
  let z := sqrt (k:ℝ)/v
  have hmin : 1000 ≤ n := by cases sharp <;> simp at hn <;> omega
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hv : (if sharp then 57 else 31) ≤ v := by
    cases sharp
    · exact (le_sqrt (by norm_num : (0:ℝ) ≤ 31) hn0.le).mpr (by
        norm_num
        exact_mod_cast (show 961 ≤ n by omega))
    · have hsharp : 3300 ≤ n := hn
      exact (le_sqrt (by norm_num : (0:ℝ) ≤ 57) hn0.le).mpr (by
        norm_num
        exact_mod_cast (show 3249 ≤ n by omega))
  have hV : v ≤ 100 := (sqrt_le_iff).mpr ⟨by norm_num, by exact_mod_cast hN⟩
  have hpos : 0 < v := sqrt_pos.mpr hn0
  have hv2 : v^2=n := sq_sqrt hn0.le
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz2 : z^2=(k:ℝ)/n := by
    dsimp only [z]
    rw [div_pow,sq_sqrt (by positivity),hv2]
  have hs : z^2 ≤ 1/2 := by
    rw [hz2]
    apply (div_le_iff₀ hn0).mpr
    have h : 2*(k:ℝ) ≤ n := by exact_mod_cast hl
    linarith only [h]
  have hs' : (1/4:ℝ) ≤ z^2 := by
    rw [hz2]
    apply (le_div_iff₀ hn0).mpr
    have h : (n:ℝ) ≤ 4*(k:ℝ) := by exact_mod_cast hu
    linarith only [h]
  have hz : 1/2 ≤ z := le_of_sq_le_sq (by linarith only [hs']) hz0
  have pv : (p:ℝ) ≤ v/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    have h : 4*(p:ℝ)^2 ≤ n := by exact_mod_cast hp
    nlinarith only [hv2,h]
  have floorH : (⌊(7/20:ℝ)*v⌋₊:ℝ) ≤ 7/20*v := Nat.floor_le (by positivity)
  have qv : (q:ℝ) ≤ 7/20*v+1 := by
    have h : (q:ℝ) ≤ (⌊(7/20:ℝ)*v⌋₊:ℝ)+1 := by exact_mod_cast hq
    linarith only [floorH,h]
  have he := low_aspect_increment_budgets_of_size sharp hv hV hz hs (Nat.cast_nonneg p)
    (Nat.cast_nonneg q) pv qv
  have hzv : z*v=sqrt (k:ℝ) := div_mul_cancel₀ _ hpos.ne'
  have hd : z^2*(q:ℝ)=(k:ℝ)*q/n := by rw [hz2]; ring
  dsimp only at he ⊢
  rw [hv2,hzv,show (8/3:ℝ)*z^2*q=(8/3)*((k:ℝ)*q/n) by rw [mul_assoc, hd]] at he
  exact ⟨he.1,fun h₁ h₂ => he.2 ((Nat.cast_le.mpr h₁).trans floorH)
    ((Nat.cast_le.mpr h₂).trans floorH)⟩

theorem low_aspect_row_budgets {n k p q : ℕ} (hn : 3300 ≤ n) (hN : n ≤ 10000)
    (hl : 2*k ≤ n) (hu : n ≤ 4*k) (hp : 4*p^2 ≤ n)
    (hq : q ≤ ⌊(7/20:ℝ)*sqrt n⌋₊+1) :
    let B := (p:ℝ)/((n:ℝ)+1)+(57/100)/sqrt (k:ℝ)+1/1000000
    let D := 1+(8/3:ℝ)*((k:ℝ)*q/n)
    B*D < (67/100)*(99/100) ∧
      (p ≤ ⌊(7/20:ℝ)*sqrt n⌋₊ → q ≤ ⌊(7/20:ℝ)*sqrt n⌋₊ →
        B*D < (57/100)*(99/100)) :=
  low_aspect_row_budgets_of_size true hn hN hl hu hp hq

#print axioms low_aspect_row_budgets_of_size
#print axioms low_aspect_row_budgets
end OpenMathResearch.LongCycleExcedances
