import FiveResidual

namespace Five.Packed
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000

set_option Elab.async false

private theorem join {a m n : ℕ} {f : ℕ → Bool}
    (h : allOn a m f) (g : allOn (a+m) n f) : allOn a (m+n) f := by
  apply List.all_eq_true.mpr
  intro i hi
  have ht := List.mem_range.mp hi
  by_cases he : i < m
  · exact allOn_ok h (a+i) (by omega) (by omega)
  · exact allOn_ok g (a+i) (by omega) (by omega)

private theorem batch0 : allOn 0 7 (res 2315 1) = true := by decide +kernel
private theorem batch7 : allOn 7 7 (res 2315 1) = true := by decide +kernel
private theorem batch14 : allOn 14 7 (res 2315 1) = true := by decide +kernel
private theorem batch21 : allOn 21 7 (res 2315 1) = true := by decide +kernel
private theorem batch28 : allOn 28 7 (res 2315 1) = true := by decide +kernel
private theorem batch35 : allOn 35 7 (res 2315 1) = true := by decide +kernel
private theorem batch42 : allOn 42 7 (res 2315 1) = true := by decide +kernel
private theorem batch49 : allOn 49 7 (res 2315 1) = true := by decide +kernel
private theorem batch56 : allOn 56 7 (res 2315 1) = true := by decide +kernel
private theorem batch63 : allOn 63 7 (res 2315 1) = true := by decide +kernel
private theorem batch70 : allOn 70 7 (res 2315 1) = true := by decide +kernel
private theorem batch77 : allOn 77 7 (res 2315 1) = true := by decide +kernel
private theorem batch84 : allOn 84 7 (res 2315 1) = true := by decide +kernel
private theorem batch91 : allOn 91 7 (res 2315 1) = true := by decide +kernel
private theorem batch98 : allOn 98 7 (res 2315 1) = true := by decide +kernel
private theorem batch105 : allOn 105 7 (res 2315 1) = true := by decide +kernel
private theorem batch112 : allOn 112 7 (res 2315 1) = true := by decide +kernel
private theorem batch119 : allOn 119 7 (res 2315 1) = true := by decide +kernel
private theorem batch126 : allOn 126 7 (res 2315 1) = true := by decide +kernel
private theorem batch133 : allOn 133 7 (res 2315 1) = true := by decide +kernel
private theorem batch140 : allOn 140 7 (res 2315 1) = true := by decide +kernel
private theorem batch147 : allOn 147 7 (res 2315 1) = true := by decide +kernel
private theorem batch154 : allOn 154 7 (res 2315 1) = true := by decide +kernel
private theorem batch161 : allOn 161 7 (res 2315 1) = true := by decide +kernel
private theorem batch168 : allOn 168 7 (res 2315 1) = true := by decide +kernel
private theorem batch175 : allOn 175 7 (res 2315 1) = true := by decide +kernel
private theorem batch182 : allOn 182 7 (res 2315 1) = true := by decide +kernel
private theorem batch189 : allOn 189 7 (res 2315 1) = true := by decide +kernel
private theorem batch196 : allOn 196 7 (res 2315 1) = true := by decide +kernel
private theorem batch203 : allOn 203 7 (res 2315 1) = true := by decide +kernel

theorem residual1 : allOn 0 210 (res 2315 1) = true :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (batch0) batch7) batch14) batch21) batch28) batch35) batch42) batch49) batch56) batch63) batch70) batch77) batch84) batch91) batch98) batch105) batch112) batch119) batch126) batch133) batch140) batch147) batch154) batch161) batch168) batch175) batch182) batch189) batch196) batch203

end Five.Packed
