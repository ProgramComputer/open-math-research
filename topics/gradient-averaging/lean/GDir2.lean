import GUpper

/-! A directional upper certificate for the displacement from site 3 to site 2. -/
noncomputable section
namespace Average

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem direction2 {d : ℕ} {x g : ℕ → V d} {v : ℕ → ℝ}
    (p : History x g) (h : Data x g v) :
    0 ≤ cut * sq (x 0) + (285693/1000000:ℝ) * dot (g 3) (x 2 - x 3) - (v 3 - v 4) := by
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 10000000 by norm_num)
  refine le_of_le_of_eq (add_nonneg (add_nonneg (add_nonneg (weighted h 0 1 1626491 (by norm_num))
      (add_nonneg (weighted h 0 2 163415 (by norm_num))
      (weighted h 1 2 1973520 (by norm_num))))
      (add_nonneg (add_nonneg (weighted h 1 3 2442318 (by norm_num))
      (weighted h 2 0 446930 (by norm_num)))
      (add_nonneg (weighted h 2 3 4607561 (by norm_num))
      (weighted h 4 0 1342976 (by norm_num)))))
      (add_nonneg (add_nonneg (add_nonneg (weighted h 4 1 2789347 (by norm_num))
      (weighted h 4 2 2917556 (by norm_num)))
      (add_nonneg (weighted h 4 3 2950121 (by norm_num))
      (square ((198000000:ℝ) • x 0 + (-283367936:ℝ) • g 0 + (-588552217:ℝ) • g 1 + (-615604316:ℝ) • g 2 + (-622475531:ℝ) • g 3)
        (1/83556000000:ℝ) (by norm_num))))
      (add_nonneg (add_nonneg (square ((413574677988:ℝ) • g 0 + (426153311111:ℝ) • g 1 + (10538563403:ℝ) • g 2 + (567715384998:ℝ) • g 3)
        (1/1279496660025375000:ℝ) (by norm_num))
      (square ((336079578343678823269:ℝ) • g 1 + (491387177143903354636:ℝ) • g 2 + (230124318684963501327:ℝ) • g 3)
        (1/880666005490633535049495821681563392:ℝ) (by norm_num)))
      (add_nonneg (square ((9305425005584512385716397557:ℝ) • g 2 + (-384733107557163396798427801:ℝ) • g 3)
        (1/353838820464424274405246578057376996448922387462248:ℝ) (by norm_num))
      (square ((1:ℝ) • g 3)
        (35993192898582697759087173969617384/716517725430007453700162611889:ℝ) (by norm_num)))))) ?_
  simp only [cut, C, p.origin, p.grad, p.three, p.two, p.one,
    sq, sd, ad, md, zd, dc]
  ring

end Average
