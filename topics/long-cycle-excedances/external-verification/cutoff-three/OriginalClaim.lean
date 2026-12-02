import LongCycleBounds.FixedThreeAllSizes

set_option autoImplicit false
namespace IndependentCutoffThree
open LongCycles LongCycleFinite LongCycleBounds.Band Polynomial

private theorem divX_of_factor {p q : ℝ[X]} (h : p = X * q) : p.divX = q := by
  ext i
  simp only [coeff_divX, h, coeff_X_mul]

/-- Use the lower row size, beginning at the pair (3,4). Dividing the actual
permutation rows by X leaves simple, strictly interlacing negative roots. -/
theorem from_lower_size (m : ℕ) (hm : 3 ≤ m) :
    StrictNegativeInterlacing (enumerator m 3).divX (enumerator (m+1) 3).divX (m-2) ∧
    WeakRealInterlacing (enumerator m 3) (enumerator (m+1) 3) := by
  have hs := LongCycleBounds.fixed_three_all_sizes (n:=m+1) (by omega)
  obtain ⟨strict,weak⟩ := hs
  refine ⟨?_, by simpa only [Nat.add_sub_cancel] using weak⟩
  rw [divX_of_factor (actual_general_cycle_row (n:=m) (k:=3) (by decide) (by omega)),
      divX_of_factor (actual_general_cycle_row (n:=m+1) (k:=3) (by decide) (by omega))]
  simpa only [Nat.add_sub_cancel, show m+1-3=m-2 by omega] using strict

end IndependentCutoffThree
