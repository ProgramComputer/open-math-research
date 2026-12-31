import Frame
import Charges

noncomputable section
namespace AdmissionClaim
variable {m : ℕ}

set_option maxHeartbeats 6000000 in
/-- Each of the seven targets has weighted width 72. The total weight is 143
and the weighted number of tests is 263. All six inputs share one prefix. -/
lemma combine {A : Algorithm m} {T c B : ℝ} (ht : 4 < T)
    {xs : List Job} (h : Seed m T xs)
    (hm : load (A.run xs) ≤ (m:ℝ)*T)
    (hq : load (A.run xs) ≤ T*(pop (A.run xs) (1*T) +
        pop (A.run xs) (2*T) +
        pop (A.run xs) (3*T) +
        pop (A.run xs) (4*T) +
        pop (A.run xs) (5*T) +
        pop (A.run xs) (6*T) +
        pop (A.run xs) (7*T)))
    (hc : 0 ≤ c) (hg : Guarantee A c B) :
    1151*(m:ℝ)*T - 1578*m ≤ c*(575*m*T) + 143*B := by
  -- Row 1, weight 12.
  have r1 := ((h.beginRow A (6*T) (by linarith) (by linarith))
    |>.step (0*T) (1*T) (by linarith only [ht]) (by linarith only [ht])
      (by linarith only [ht]) (Or.inl (by linarith only [ht]))
    |>.step (2*T) (3*T) (by linarith only [ht]) (by linarith only [ht])
      (by linarith only [ht]) (Or.inl (by linarith only [ht]))
    |>.step (4*T) (5*T) (by linarith only [ht]) (by linarith only [ht])
      (by linarith only [ht]) (Or.inl (by linarith only [ht]))).finish hc hg
  -- Row 2, weight 36.
  have r2 := ((h.beginRow A (4*T) (by linarith) (by linarith))
    |>.step (0*T) (2*T) (by linarith only [ht]) (by linarith only [ht])
      (by linarith only [ht]) (Or.inl (by linarith only [ht]))
    |>.step (5*T) (7*T) (by linarith only [ht]) (by linarith only [ht])
      (by linarith only [ht]) (Or.inr (by linarith only [ht]))).finish hc hg
  -- Row 3, weight 20.
  have r3 := ((h.beginRow A (6*T) (by linarith) (by linarith))
    |>.step (0*T) (3*T) (by linarith only [ht]) (by linarith only [ht])
      (by linarith only [ht]) (Or.inl (by linarith only [ht]))).finish hc hg
  -- Row 4, weight 36.
  have r4 := ((h.beginRow A (6*T) (by linarith) (by linarith))
    |>.step (0*T) (1*T) (by linarith only [ht]) (by linarith only [ht])
      (by linarith only [ht]) (Or.inl (by linarith only [ht]))
    |>.step (2*T) (4*T) (by linarith only [ht]) (by linarith only [ht])
      (by linarith only [ht]) (Or.inl (by linarith only [ht]))).finish hc hg
  -- Row 5, weight 15.
  have r5 := ((h.beginRow A 1 (by linarith) (by linarith))
    |>.step (1*T) (5*T) (by linarith only [ht]) (by linarith only [ht])
      (by linarith only [ht]) (Or.inr (by linarith only [ht]))).finish hc hg
  -- Row 6, weight 24.
  have r6 := ((h.beginRow A (2*T) (by linarith) (by linarith))
    |>.step (0*T) (1*T) (by linarith only [ht]) (by linarith only [ht])
      (by linarith only [ht]) (Or.inl (by linarith only [ht]))
    |>.step (3*T) (6*T) (by linarith only [ht]) (by linarith only [ht])
      (by linarith only [ht]) (Or.inr (by linarith only [ht]))).finish hc hg
  have cap₁ := mul_le_mul_of_nonneg_left hm hc
  have cap₂ := mul_le_mul_of_nonneg_left hq hc
  linarith only [r1,r2,r3,r4,r5,r6,cap₁,cap₂]

end AdmissionClaim
