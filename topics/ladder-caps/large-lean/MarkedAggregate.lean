import Mathlib.Tactic

namespace MarkedAggregate

/-- Integer denominator of the marked size series after summing the exterior columns. -/
def den {R : Type*} [CommRing R] (u : R) : R :=
  2*u^7 - 44*u^6 + 437*u^5 + 1495*u^4 - 8993*u^3 - 47610*u^2 - 24334*u + 279841

/-- Integer numerator for the stream of signed tails. The scale on the left is 1022062472. -/
def tailNum {R : Type*} [CommRing R] (u : R) : R :=
  -256018014*u^6 + 1507856310*u^5 - 22885968829*u^4 - 89868795758*u^3 + 469677578693*u^2 + 4131108827463*u + 17087827721671

/-- Eliminate the four interior states without dividing by a polynomial.
The constant exterior entrance and exit vectors have been cleared by 22606. -/
theorem eliminate {R : Type*} [CommRing R] (u x0 x1 x2 x3 : R)
    (h0 : -u*x0 + u*x1 - 2*u*x2 + 23*x0 = 44206)
    (h1 : -u*x0 - u*x1 + 23*x1 = 4462)
    (h2 : -u^3*x2 - u^3*x3 - u^2*x0 + u^2*x1 - 3*u^2*x2 + 23*x2 = 22103*u)
    (h3 : -u^2*x3 - u*x0 + u*x1 - 2*u*x2 + 23*x3 = 22103)
    : den u * (19872*x0 - 24334*x1 + 22103*x2) = -1934260992*u^6 + 15773055460*u^5 + 62195319268*u^4 - 295819312750*u^3 - 1216538787250*u^2 + 4920873858935*u + 9367170403108 := by
  unfold den
  linear_combination (-44206*u^6 + 412850*u^5 + 1473794*u^4 - 7462074*u^3 - 30356665*u^2 - 23384974*u + 241782624) * h0 + (4462*u^6 - 555220*u^5 - 662308*u^4 + 12667434*u^3 + 39798257*u^2 + 2360398*u - 296071778) * h1 + (44206*u^4 + 102626*u^3 - 12709225*u^2 - 2360398*u + 268927201) * h2 + (-44206*u^5 - 102626*u^4 + 11692487*u^3) * h3

/-- Subtract the partial-size series from its value at one. -/
theorem tail_identity {R : Type*} [CommRing R] [IsDomain R] (u g h : R)
    (hu : 1-u ≠ 0)
    (hg : den u * g = -1934260992*u^6 + 15773055460*u^5 + 62195319268*u^4 - 295819312750*u^3 - 1216538787250*u^2 + 4920873858935*u + 9367170403108)
    (hh : (1-u)*h = 128009007-2*g) : den u * h = tailNum u := by
  apply mul_left_cancel₀ hu
  calc
    (1-u)*(den u*h) = den u*((1-u)*h) := by ring
    _ = den u*(128009007-2*g) := by rw [hh]
    _ = den u*128009007-2*(den u*g) := by ring
    _ = (1-u)*tailNum u := by rw [hg]; unfold den tailNum; ring

#print axioms MarkedAggregate.eliminate
#print axioms MarkedAggregate.tail_identity
end MarkedAggregate
