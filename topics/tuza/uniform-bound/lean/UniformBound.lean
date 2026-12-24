import Init

/-!
Supporting lemmas for a bound on triangle covers. This file checks the
selection on five vertices, the local costs and the numerical conclusion.
The graph constructions and their estimates are inputs on paper.
-/
namespace TuzaUniform

/-- Every triangle-free graph on five vertices has three vertices with
at most one edge. The ten variables stand for the unordered pairs. -/
theorem fiveVertices (ab ac ad ae bc bd be cd ce de : Prop)
    (abc : ¬ (ab ∧ ac ∧ bc)) (abd : ¬ (ab ∧ ad ∧ bd))
    (abe : ¬ (ab ∧ ae ∧ be)) (_acd : ¬ (ac ∧ ad ∧ cd))
    (ace : ¬ (ac ∧ ae ∧ ce)) (_ade : ¬ (ad ∧ ae ∧ de))
    (_bcd : ¬ (bc ∧ bd ∧ cd)) (bce : ¬ (bc ∧ be ∧ ce))
    (bde : ¬ (bd ∧ be ∧ de)) (cde : ¬ (cd ∧ ce ∧ de)) :
    (¬ab ∧ ¬ac) ∨ (¬ab ∧ ¬ad) ∨ (¬ab ∧ ¬ae) ∨
    (¬ac ∧ ¬ad) ∨ (¬ac ∧ ¬ae) ∨ (¬ad ∧ ¬ae) ∨
    (¬ab ∧ ¬bc) ∨ (¬ab ∧ ¬bd) ∨ (¬ab ∧ ¬be) ∨
    (¬bc ∧ ¬bd) ∨ (¬bc ∧ ¬be) ∨ (¬bd ∧ ¬be) ∨
    (¬ac ∧ ¬bc) ∨ (¬ac ∧ ¬cd) ∨ (¬ac ∧ ¬ce) ∨
    (¬bc ∧ ¬cd) ∨ (¬bc ∧ ¬ce) ∨ (¬cd ∧ ¬ce) ∨
    (¬ad ∧ ¬bd) ∨ (¬ad ∧ ¬cd) ∨ (¬ad ∧ ¬de) ∨
    (¬bd ∧ ¬cd) ∨ (¬bd ∧ ¬de) ∨ (¬cd ∧ ¬de) ∨
    (¬ae ∧ ¬be) ∨ (¬ae ∧ ¬ce) ∨ (¬ae ∧ ¬de) ∨
    (¬be ∧ ¬ce) ∨ (¬be ∧ ¬de) ∨ (¬ce ∧ ¬de) := by
  grind

/-- The cost is measured in sixteenths of an expected edge.
An active star with n partners fires on at most 2^n - 1 of the
2^(n+1) colorings relative to the common tail. -/
theorem starRate (n : Nat) (hn : n ≤ 3) :
    16 * (2^n - 1) ≤ 7 * 2^(n+1) := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases with h | h | h | h <;> subst n <;> decide

/-- Budget for the group rules plus the center in the same units. -/
theorem groupImprovement (d cost : Nat)
    (h : (d = 2 ∧ cost ≤ 30) ∨
         (3 ≤ d ∧ d ≤ 4 ∧ cost + 48 ≤ 18 + 16*d + 21 + 6) ∨
         (5 ≤ d ∧ cost + 48 ≤ 18 + 16*d + 24 + 4)) :
    cost + 2 ≤ 16*d := by omega

/-- The first coloring inequality with a saving of z, before elimination.
J is the count of distinct hinges. x + charged = u. -/
theorem residualGain
    (k t a m p eta h y z l b J r d D u alpha x charged g : Nat)
    (size : a + m + eta = k)
    (res : r + t + p = 3*(a + m) + h + y)
    (page : d + t + l + h + b = 3*(a + m) + J)
    (gap : D + t + 2*a + p + J = 4*k + 6*eta)
    (regional : alpha + t + a + u = 3*k)
    (split : x + charged = u)
    (slack : g + 27*t + 12*eta + 9*r + d + 3*D + 2*alpha + 2*x = 72*k)
    (color : 12*t + 4*a + 8*h + 9*y + z ≤
      4*(3*k + 3*a + p) + 8*p + 12*k + 2*charged + l + b + 2*J) :
    z ≤ g := by omega

/-- Numerical implication of the common-state estimates. The cover
and packing parameters and all graph counts are abstract natural numbers.
No graph inequalities are proved by this declaration. -/
theorem fromCounts
    (k t a m p T eta h y z l b J r d u alpha x sigma cp v g : Nat)
    (size : a + m + eta = k) (blue : p + T = m)
    (groups : l + z = y) (hinges : J ≤ b)
    (regional : alpha + t + a + u = 3*k)
    (rootIdentity : cp + u + 2*T = a + sigma)
    (split : x ≤ u)
    (res : r + t + p = 3*(a + m) + h + y)
    (page : d + t + l + h + b = 3*(a + m) + J)
    (matching : cp + v + T ≤ x + 2*alpha + r + sigma)
    (region : T ≤ alpha + sigma)
    (gain : z ≤ g)
    (certificate : 235*t + 4*alpha + 4*sigma + 53*r + 4*g ≤ 624*k) :
    81*t ≤ 215*k := by
  have h₁ : 2*t + p + 6*eta ≤ z + 6*k := by omega
  have h₂ : 3*t + u + alpha + 5*eta ≤ g + 8*k + T := by omega
  have h₃ : 3*k ≤ t + 3*u + 3*alpha + r + T := by omega
  have h₄ : 8*t ≤ 21*k + 3*g + r + 4*alpha + 4*sigma := by omega
  omega

end TuzaUniform

namespace TuzaUniform

/-- The final coefficient with the replacement-cover estimate. The variables
are nonnegative counts and cTwice is twice the paper's C. The two terms
f1 and f2 allow quantified savings on the coloring lists, in integral units. -/
theorem fromSwitches
    (k t a m p eta T alpha u x cp cu c3 sigma r d v b J D z g L M cTwice N f1 f2 : Nat)
    (size : a+m+eta = k) (source : p+T = m)
    (rootIdentity : cp+u+2*T = a+sigma)
    (occupancy : 2*k+c3+p = a+3*m+cp+cu)
    (regional : t+a+u+alpha = 3*k) (split : x ≤ u)
    (hinges : J ≤ b) (region : T ≤ alpha+sigma)
    (groups : z+6*(a+m)+J = r+d+2*t+p+b)
    (gap : D+t+2*a+p+J = 4*k+6*eta) (full : c3 ≤ D)
    (matching : M+v+cp+T = x+2*alpha+r+sigma)
    (first : g+27*t+12*eta+9*r+d+3*D+2*alpha+2*x = 72*k)
    (second : L+2*u = g+4*r+2*x)
    (score : cTwice+4*J = 2*v+2*cu+3*c3)
    (residual : N+t+p = 3*(a+m)+2*J+u+2*cTwice)
    (firstSave : z+f1 ≤ g) (secondSave : z+f2 ≤ L) :
    344*t ≤ 913*k ∧ 3440*t+25*f1+103*f2 ≤ 9130*k := by
  have cert : 9130*k + 96*T + 25*z + 240*c3 + 103*z + 14*J + 56*x =
      3440*t + 24*(N+alpha) + 2470*eta + 96*(alpha+sigma) + 648*r +
      142*d + 10*v + 25*g + 106*M + 240*D + 103*L + 114*z + 14*b + 56*u := by
    grind
  grind

end TuzaUniform
