import FiveResidual

namespace Five.Packed
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000

private theorem join {a m n : ℕ} {f : ℕ → Bool}
    (h : allOn a m f) (g : allOn (a+m) n f) : allOn a (m+n) f := by
  apply List.all_eq_true.mpr
  intro i hi
  have ht := List.mem_range.mp hi
  by_cases he : i < m
  · exact allOn_ok h (a+i) (by omega) (by omega)
  · exact allOn_ok g (a+i) (by omega) (by omega)

private theorem batch0 : allOn 0 30 (res 2315 1) = true := by decide +kernel
private theorem batch30 : allOn 30 30 (res 2315 1) = true := by decide +kernel
private theorem batch60 : allOn 60 30 (res 2315 1) = true := by decide +kernel
private theorem batch90 : allOn 90 30 (res 2315 1) = true := by decide +kernel
private theorem batch120 : allOn 120 30 (res 2315 1) = true := by decide +kernel
private theorem batch150 : allOn 150 30 (res 2315 1) = true := by decide +kernel
private theorem batch180 : allOn 180 30 (res 2315 1) = true := by decide +kernel

theorem residual1 : allOn 0 210 (res 2315 1) = true :=
  join (join (join (join (join (join (batch0) batch30) batch60) batch90) batch120) batch150) batch180

end Five.Packed
