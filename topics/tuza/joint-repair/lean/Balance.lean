import Mathlib.Tactic.Linarith

/-!
An integer certificate for the joint repair inequality. All terms are
ordinary natural numbers. The hypotheses keep all subtractions exact.
-/
namespace TuzaJoint

set_option maxHeartbeats 2000000 in
theorem balance {k tau a m p T eta u v cp cu c J D sigma alpha x r d : ℕ}
    (_he : eta + (a + m) = k)
    (ht : T + p = m)
    (ha : alpha + (tau + a + u) = 3*k)
    (hs : sigma + a = cp + u + 2*T)
    (hi : 2*k + c + 2*a + p = 3*(a+m) + (cp+cu))
    (hd : D + (tau + 2*a + p + J) = 4*k + 6*eta)
    (hw : c ≤ D)
    (hm : cp + v + T ≤ x + 2*alpha + r + sigma)
    (hr : T ≤ alpha + sigma)
    (hg : 27*tau + 12*eta + 9*r + d + 3*D + 2*alpha + 2*x ≤ 72*k)
    (hl : 27*tau + 12*eta + 5*r + d + 3*D + 2*alpha + 2*u ≤ 72*k)
    (hf : tau + cp + v + p + 2*T + 8*J ≤
      3*(a+m) + 2*J + 2*(2*v + 2*cu + 3*c) + u + 2*alpha + 2*sigma) :
    1273*tau ≤ 3378*k := by
  linarith only [_he,ht,ha,hs,hi,hd,hw,hm,hr,hg,hl,hf, Nat.zero_le alpha,Nat.zero_le v,Nat.zero_le sigma,Nat.zero_le r,Nat.zero_le d,Nat.zero_le eta]

#print axioms balance
end TuzaJoint
