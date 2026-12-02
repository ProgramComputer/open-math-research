import ThreeCyclePhysical

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace OpenMathResearch.LongCycleExcedances

/-- Exact upper-rounded radial error units at degrees 24 through 96.
The table identity below is checked by the Lean kernel. -/
def cycleRadialUnits (i : Fin 73) (weighted : Bool) : ℕ :=
  let values : Array ℕ := if weighted then #[
    11183945, 10481176, 9836899, 9244340, 8697766, 8192283, 7723679, 7288312,
    6883011, 6505004, 6151854, 5821412, 5511773, 5221245, 4948316, 4691633,
    4449979, 4222260, 4007483, 3804751, 3613245, 3432223, 3261002, 3098960,
    2945522, 2800162, 2662393, 2531766, 2407863, 2290298, 2178712, 2072770,
    1972160, 1876590, 1785788, 1699499, 1617482, 1539512, 1465379, 1394884,
    1327839, 1264068, 1203404, 1145691, 1090779, 1038528, 988805, 941486,
    896450, 853585, 812785, 773947, 736977, 701782, 668276, 636377,
    606007, 577092, 549561, 523348, 498388, 474623, 451993, 430444,
    409925, 390386, 371780, 354062, 337190, 321122, 305821, 291250,
    277374] else #[
    3469778, 3271734, 3087903, 2916831, 2757285, 2608210, 2468685, 2337902,
    2215147, 2099785, 1991248, 1889027, 1792665, 1701746, 1615896, 1534774,
    1458068, 1385493, 1316790, 1251717, 1190056, 1131601, 1076165, 1023571,
    973660, 926278, 881286, 838552, 797954, 759376, 722711, 687858,
    654722, 623213, 593249, 564749, 537638, 511847, 487309, 463961,
    441743, 420600, 400477, 381325, 363096, 345744, 329226, 313502,
    298533, 284282, 270714, 257796, 245497, 233786, 222636, 212019,
    201910, 192283, 183117, 174388, 166077, 158162, 150624, 143447,
    136612, 130103, 123904, 118001, 112380, 107026, 101928, 97072,
    92448]
  values[i.val]?.getD 0

private theorem cycle_radial_rounding_checked : ∀ i : Fin 73, ∀ b : Bool,
    ((cycleRadialUnits i b : ℕ) : ℤ) =
      ⌈(10^7:ℚ)*twoCycleBudget (24+i.val) b⌉ := by decide +kernel

theorem cycle_radial_units_antitone : ∀ i j : Fin 73, ∀ b : Bool, i ≤ j →
    cycleRadialUnits j b ≤ cycleRadialUnits i b := by decide +kernel

theorem cycle_table_via_units {n m : ℕ} (hn : 0<n) (lo : n≤4*m) (hi : m≤n) (w : Bool) :
    let d := 96*m/n
    let id : Fin 73 := ⟨d-24,by
      have h : 96*m/n < 97 := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
      dsimp only [d]
      omega⟩
    cycleTableBudget n m w = (cycleRadialUnits id w:ℚ)/10^7 := by
  have hd : 24 ≤ 96*m/n := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have hD : 96*m/n < 97 := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
  let i : Fin 73 := ⟨96*m/n-24,by omega⟩
  have h := cycle_radial_rounding_checked i w
  have ix : 24+i.val=96*m/n := by dsimp only [i]; omega
  rw [ix] at h
  change (↑⌈(10^7:ℚ)*twoCycleBudget (96*m/n) w⌉:ℚ)/10^7 = (cycleRadialUnits i w:ℚ)/10^7
  simp only [←h,Int.cast_natCast]

#print axioms cycle_table_via_units
#print axioms cycle_radial_units_antitone
end OpenMathResearch.LongCycleExcedances
