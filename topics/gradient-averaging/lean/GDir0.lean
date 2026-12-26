import GUpper

/-! A directional upper certificate for the displacement from site 3 to site 0. -/
noncomputable section
namespace Average

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem direction0 {d : ℕ} {x g : ℕ → V d} {v : ℕ → ℝ}
    (p : History x g) (h : Data x g v) :
    0 ≤ cut * sq (x 0) + (36619/10000000:ℝ) * dot (g 3) (x 0 - x 3) - (v 3 - v 4) := by
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 10000000 by norm_num)
  refine le_of_le_of_eq (add_nonneg (add_nonneg (add_nonneg (weighted h 0 1 1975576 (by norm_num))
      (add_nonneg (weighted h 1 2 2248536 (by norm_num))
      (weighted h 1 3 2788936 (by norm_num))))
      (add_nonneg (add_nonneg (weighted h 2 0 608822 (by norm_num))
      (weighted h 2 3 4423320 (by norm_num)))
      (add_nonneg (weighted h 4 0 1366754 (by norm_num))
      (weighted h 4 1 3061896 (by norm_num)))))
      (add_nonneg (add_nonneg (weighted h 4 2 2783606 (by norm_num))
      (add_nonneg (weighted h 4 3 2787744 (by norm_num))
      (square ((99000000:ℝ) • x 0 + (-144192547:ℝ) • g 0 + (-323030028:ℝ) • g 1 + (-293670433:ℝ) • g 2 + (-294106992:ℝ) • g 3)
        (1/20889000000:ℝ) (by norm_num))))
      (add_nonneg (add_nonneg (square ((3285565808781:ℝ) • g 0 + (3590264555444:ℝ) • g 1 + (-16486646492241:ℝ) • g 2 + (16489997128016:ℝ) • g 3)
        (1/325271015069319000000:ℝ) (by norm_num))
      (square ((200692264458673664:ℝ) • g 1 + (484815472483846221:ℝ) • g 2 + (-80338187232481189:ℝ) • g 3)
        (1/16319844144258248830764939928704:ℝ) (by norm_num)))
      (add_nonneg (square ((265739201821860594025459:ℝ) • g 2 + (-167299431392969868086043:ℝ) • g 3)
        (1/1319962103684475091716707229124232273091456:ℝ) (by norm_num))
      (square ((1:ℝ) • g 3)
        (4491018548769537611110048862/2923131220040466534280049:ℝ) (by norm_num)))))) ?_
  simp only [cut, C, p.origin, p.grad, p.three, p.two, p.one,
    sq, sd, ad, md, zd, dc]
  ring

end Average
