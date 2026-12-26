import NData

/-!
An exact bound on deviations from a constant-gradient trajectory.

The interpolation weights from `norm-upper.json` have common denominator
10¹³. The five remaining terms are a completion of squares for the scalar
residual matrix, applied coordinatewise. The final identity checks that
their sum gives precisely the claimed bound, including cancellation of
every function value.
-/

noncomputable section
namespace Stationarity
open Average

variable {d : ℕ}

private lemma weighted {x g : ℕ → V d} {v : ℕ → ℝ} (t : Data x g v)
    (i j : ℕ) (hi : i < 5) (hj : j < 5) (w : ℝ) (hw : 0 ≤ w) :
    0 ≤ w * (v i - v j - C (g i) (g j) (x i) (x j)) :=
  mul_nonneg hw (sub_nonneg.mpr (t ⟨i, hi⟩ ⟨j, hj⟩))

private lemma square (p : V d) (w : ℝ) (hw : 0 ≤ w) : 0 ≤ w * Average.sq p :=
  mul_nonneg hw (snn p)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem upper {x g : ℕ → V d} {v : ℕ → ℝ} (p : History x g) (t : Data x g v) :
    Average.sq (g 3) + tilt * E g ≤ (B + tilt * eps) * Average.sq (x 0) := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 10000000000000 by norm_num)
  refine le_of_le_of_eq (add_nonneg (add_nonneg (add_nonneg (add_nonneg (weighted t 0 1 (by decide) (by decide) 1095788801570 (by norm_num))
      (weighted t 0 2 (by decide) (by decide) 165864964308 (by norm_num)))
      (add_nonneg (weighted t 0 3 (by decide) (by decide) 82 (by norm_num))
      (add_nonneg (weighted t 1 0 (by decide) (by decide) 74 (by norm_num))
      (weighted t 1 2 (by decide) (by decide) 1877091209712 (by norm_num)))))
      (add_nonneg (add_nonneg (weighted t 1 3 (by decide) (by decide) 1749525889363 (by norm_num))
      (add_nonneg (weighted t 2 0 (by decide) (by decide) 426634185021 (by norm_num))
      (weighted t 2 1 (by decide) (by decide) 60 (by norm_num))))
      (add_nonneg (weighted t 2 3 (by decide) (by decide) 8038443213350 (by norm_num))
      (add_nonneg (weighted t 3 0 (by decide) (by decide) 44933280995 (by norm_num))
      (weighted t 3 1 (by decide) (by decide) 1473359131508 (by norm_num))))))
      (add_nonneg (add_nonneg (add_nonneg (weighted t 3 2 (by decide) (by decide) 5138495515639 (by norm_num))
      (weighted t 3 4 (by decide) (by decide) 3478685390407 (by norm_num)))
      (add_nonneg (weighted t 4 0 (by decide) (by decide) 790086299870 (by norm_num))
      (add_nonneg (weighted t 4 1 (by decide) (by decide) 1057469166011 (by norm_num))
      (weighted t 4 2 (by decide) (by decide) 1283625708772 (by norm_num)))))
      (add_nonneg (add_nonneg (weighted t 4 3 (by decide) (by decide) 347504215754 (by norm_num))
      (add_nonneg (square ((33499072885035222156483:ℝ) • x 0 +
        (-43739999448076639767500:ℝ) • g 0 +
        (-58542593062668902942750:ℝ) • g 1 +
        (-71062854529261470073000:ℝ) • g 2 +
        (-19238194875401878098500:ℝ) • g 3)
        (1/3709087044652237112945494322881500:ℝ) (by norm_num))
      (square ((592159824887075022119788805307777956:ℝ) • g 0 +
        (203225208376746564190350618431861222:ℝ) • g 1 +
        (-1803913100651497133868359174432895903:ℝ) • g 2 +
        (1008971193139214570039838735363588445:ℝ) • g 3)
        (1/28525325781946857456902293764977562005094747169573993340019624:ℝ) (by norm_num))))
      (add_nonneg (square ((2405647679301460243231632082632024518338:ℝ) • g 1 +
        (6222302254401958289750706557531391271129:ℝ) • g 2 +
        (-1534333453395266750282435057450337601182:ℝ) • g 3)
        (1/12820751176636359980134217070083180633004275761888201039394254912373587414152:ℝ) (by norm_num))
      (add_nonneg (square ((534891141654413855984153591651941369732685931262:ℝ) • g 2 +
        (-185894484413925610110340755413328806686720579577:ℝ) • g 3)
        (1/33306486356098499965037273037190072405076946560082109925863473872008699211706689923474479504:ℝ) (by norm_num))
      (square ((1:ℝ) • g 3)
        (4514293427889529699802248928429448139869425384127665/12837387399705932543619686199646592873584462350288:ℝ) (by norm_num))))))) ?_
  simp only [B, D, tilt, eps, E, C, p.origin, p.grad, p.three, p.two, p.one,
    Average.sq, sd, ad, md, zd, dc]
  ring

end Stationarity
