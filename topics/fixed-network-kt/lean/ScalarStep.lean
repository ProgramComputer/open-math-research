import ScalarMid
import ScalarSlack

/-! The two children of a betting node split the parent's chord defect. -/
namespace Gossip

private theorem split (n : ℕ) {s a : ℝ} (hs : |s| ≤ n) (ha : |a| ≤ 1) :
    gap (n+1) (s+1) a + gap (n+1) (s-1) a = 2*gap n s a ∧
    gap (n+1) (s+1) a - gap (n+1) (s-1) a =
      2*h n s + a*(h (n+1) (s+1)-h (n+1) (s-1)) - 2*h (n+1) (s+a) := by
  have eq : F (n+2) (s+1-1) = F (n+2) (s-1+1) := by ring_nf
  rw [F_minus (n+1) (fp hs), F_plus (n+1) (fm hs)] at eq
  have st : h (n+1) (s+1)+h (n+1) (s-1) = 2*h n s := by
    linarith only [eq, F_plus n hs, F_minus n hs]
  unfold gap
  rw [show s+1+a = s+a+1 by ring, show s-1+a = s+a-1 by ring,
    F_plus (n+1) (added hs ha), F_minus (n+1) (added hs ha),
    F_plus n hs, F_minus n hs]
  constructor <;> linarith only [congrArg (fun z => a*z) st]

theorem local_step (n : ℕ) {s a y b : ℝ} (hs : |s| ≤ n) (ha : |a| ≤ 1)
    (hy : |y| ≤ 1) (hb : 0 ≤ b) (hd : |y-a| ≤ b * (1-|a|)) :
    |h (n+1) (s+y) - h (n+1) (s+a)| ≤ 21 * b * gap n s a := by
  have gp := abs_le.mp (gap_change (n+1) (fp hs) ha hy hb hd)
  have gm := abs_le.mp (gap_change (n+1) (fm hs) ha hy hb hd)
  have prod : |(y-a)*(h (n+1) (s+1)-h (n+1) (s-1))| ≤ 40 * b * gap n s a := by
    rw [abs_mul]
    refine (mul_le_mul hd (endpoint n hs) (abs_nonneg _) (mul_nonneg hb (sub_nonneg.mpr ha))).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (gap_lower n hs ha) hb]
  obtain ⟨ga,da⟩ := split n hs ha
  have dy := (split n hs hy).2
  apply abs_le.mpr
  constructor <;> linarith only [gp.1,gp.2,gm.1,gm.2,da,dy,(abs_le.mp prod).1,
    (abs_le.mp prod).2,congrArg (fun z => b*z) ga]

end Gossip
