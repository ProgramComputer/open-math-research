import GUpper

/-! A directional upper certificate for the displacement from site 3 to site 1. -/
noncomputable section
namespace Average

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem direction1 {d : ℕ} {x g : ℕ → V d} {v : ℕ → ℝ}
    (p : History x g) (h : Data x g v) :
    0 ≤ cut * sq (x 0) + (2571/10000000:ℝ) * dot (g 3) (x 1 - x 3) - (v 3 - v 4) := by
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 10000000 by norm_num)
  refine le_of_le_of_eq (add_nonneg (add_nonneg (add_nonneg (weighted h 0 1 1965874 (by norm_num))
      (add_nonneg (weighted h 0 2 18953 (by norm_num))
      (weighted h 1 2 2230024 (by norm_num))))
      (add_nonneg (add_nonneg (weighted h 1 3 2804317 (by norm_num))
      (weighted h 2 0 615235 (by norm_num)))
      (add_nonneg (weighted h 2 3 4342604 (by norm_num))
      (weighted h 4 0 1369592 (by norm_num)))))
      (add_nonneg (add_nonneg (add_nonneg (weighted h 4 1 3068467 (by norm_num))
      (weighted h 4 2 2708862 (by norm_num)))
      (add_nonneg (weighted h 4 3 2853079 (by norm_num))
      (square ((198000000:ℝ) • x 0 + (-288983912:ℝ) • g 0 + (-647446537:ℝ) • g 1 + (-571569882:ℝ) • g 2 + (-601999669:ℝ) • g 3)
        (1/83556000000:ℝ) (by norm_num))))
      (add_nonneg (add_nonneg (square ((1402084749512:ℝ) • g 0 + (1101857312137:ℝ) • g 1 + (-8527467728518:ℝ) • g 2 + (6781800166869:ℝ) • g 3)
        (1/69403195100844000000:ℝ) (by norm_num))
      (square ((9433241653161919:ℝ) • g 1 + (28800496789750414:ℝ) • g 2 + (-5844592097458933:ℝ) • g 3)
        (1/10475153774204877635242648954176:ℝ) (by norm_num)))
      (add_nonneg (square ((3540794633527580711:ℝ) • g 2 + (-2054490894180629773:ℝ) • g 3)
        (38/3306715970806172094745480054790296491:ℝ) (by norm_num))
      (square ((1:ℝ) • g 3)
        (156266240274575865759/38948740968803387821:ℝ) (by norm_num)))))) ?_
  simp only [cut, C, p.origin, p.grad, p.three, p.two, p.one,
    sq, sd, ad, md, zd, dc]
  ring

end Average
