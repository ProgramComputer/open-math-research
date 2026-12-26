import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Risk-sensitive Bahncard

Himmelreich, Christianson and Wierman (e-Energy 2026), pp. 242–243, 247.
Time t = (1-b)T/C, p = 1-δ. The purchase threshold is a nonnegative
extended random variable with a continuous CDF on the real line.
We describe laws by CDFs, including missing mass at infinity.
-/
noncomputable section
namespace Card
abbrev Fn := ℝ → ℝ

structure Market where
  b : ℝ
  p : ℝ
  bp : 0 < b
  bl : b < 1
  pp : 0 < p
  pl : p ≤ 1

def ContinuousAtR (f : Fn) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ y, x-d ≤ y → y ≤ x+d →
    f x - ε ≤ f y ∧ f y ≤ f x + ε

structure Law (f : Fn) : Prop where
  mono : Monotone f
  zero : ∀ x, x ≤ 0 → f x = 0
  top : ∀ x, f x ≤ 1
  cont : ∀ x, ContinuousAtR f x

/-- A left-endpoint sum on any partition starting at or below zero. -/
inductive SumTo (f : Fn) : ℝ → ℝ → Prop
  | start {x} (hx : x ≤ 0) : SumTo f x 0
  | step {x y z} (prev : SumTo f x z) (h : x ≤ y) : SumTo f y (z+(y-x)*f x)

/-- For a nondecreasing integrand vanishing on the negative half-line,
the lower Darboux integral. -/
def area (f : Fn) (x : ℝ) : ℝ := sSup {w | SumTo f x w}

def time (m : Market) (C T : ℝ) : ℝ := (1-m.b)*T/C

/-- Probability of a bill at most z. A purchase by time t costs
C(1+X)+bT, otherwise the bill is T. The events are disjoint. -/
def billCDF (m : Market) (C T : ℝ) (f : Fn) (z : ℝ) : ℝ :=
  f (min (time m C T) ((z-m.b*T)/C-1)) +
  if T ≤ z then 1-f (time m C T) else 0

/-- Mean over the costliest p fraction. Its CDF is the excess of
the bill CDF over 1-p, clipped below at zero and divided by p.
The bill never exceeds T+C. This includes fractional boundary atoms. -/
def risk (m : Market) (C T : ℝ) (f : Fn) : ℝ :=
  T+C-area (fun z => max 0 (billCDF m C T f z - (1-m.p))) (T+C) / m.p

def Meets (m : Market) (C : ℝ) (f : Fn) (α : ℝ) : Prop :=
  ∀ T, 0 < T → risk m C T f ≤ α * min T (C + m.b*T)

def Best (m : Market) (C α : ℝ) : Prop :=
  (∃ f, Law f ∧ Meets m C f α) ∧ ∀ g, Law g → ∀ a, Meets m C g a → α ≤ a

def ratio (m : Market) (l : ℝ) := 1 + (1-m.b)*l

/-- A right derivative, stated directly by the difference quotients. -/
def Rate (f : Fn) (x v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ y, x < y → y ≤ x+d →
    (v-ε)*(y-x) ≤ f y - f x ∧ f y - f x ≤ (v+ε)*(y-x)

/-- Theorem 4.1 with α = 1+(1-b)l. At kink times take the branch
for the interval on the right. The inverse is specified by its graph
on the strictly increasing part. -/
def SystemAt (m : Market) (l : ℝ) (f : Fn) (t : ℝ) : Prop :=
  if t < 1 then
    if f t < m.p then Rate f t (f t + m.p*l)
    else ∃ u, 0 ≤ u ∧ u < t ∧ f u = f t - m.p ∧
      Rate f t (m.p*(1+l)/(t-u))
  else if 1-m.p < f (t-1) then
    Rate f t (f t - 1 + m.b*m.p*l)
  else if f t - f (t-1) ≤ m.p then
    Rate f t (f t - f (t-1) - m.p*(1-m.b*l))
  else ∃ u, 0 ≤ u ∧ u < t ∧ f u = f t - m.p ∧
    Rate f t (m.p*m.b*l/(t-u))

/-- Integrate to the first hit of one or first nonpositive right rate.
There is no post-rejection equation imposed on the stopped path. -/
structure Shot (m : Market) (l : ℝ) (f : Fn) (r : ℝ) : Prop where
  law : Law f
  pos : 0 < r
  strict : ∀ x y, 0 ≤ x → x < y → y ≤ r → f x < f y
  ode : ∀ t, 0 ≤ t → t < r → SystemAt m l f t
  live : ∀ t, 1 ≤ t → t < r →
    m.p*(1-m.b*l) < f t - min (f (t-1)) (1-m.p)
  stop : f r = 1 ∨ (1 ≤ r ∧ f r - min (f (r-1)) (1-m.p) ≤ m.p*(1-m.b*l))

def Interior (l : ℝ) : Prop := 0 < l ∧ l < 1

/-- Equal endpoints encode an exact hit. -/
def Run (signal : ℝ → ℝ) (lo hi : ℕ → ℝ) : Prop :=
  lo 0 = 0 ∧ hi 0 = 1 ∧ ∀ n,
    let x := (lo n + hi n)/2
    lo (n+1) = (if signal x ≤ 0 then x else lo n) ∧
    hi (n+1) = (if 0 ≤ signal x then x else hi n)

def Converges (signal : ℝ → ℝ) (x : ℝ) : Prop :=
  (∃ lo hi, Run signal lo hi) ∧ ∀ lo hi, Run signal lo hi → ∀ n,
    lo n ≤ x ∧ x ≤ hi n ∧ hi n - lo n ≤ 1/(2:ℝ)^n

/-- Exact integration, both rejection tests, and optimality over
all continuous strategies in the original units. -/
def ExactClaim : Prop :=
  ∀ m : Market, ∃ x, Interior x ∧ (∀ C, 0 < C → Best m C (ratio m x)) ∧
    (∃ f, Law f ∧ (∀ t, 0 ≤ t → SystemAt m x f t) ∧
       (∃ r, ∀ t, r ≤ t → f t = 1-m.b*m.p*x) ∧
       ∀ C T, 0 < C → 0 < T → risk m C T f = ratio m x * min T (C + m.b*T)) ∧
    (∀ l, Interior l → ∃ f r, Shot m l f r) ∧
    (∀ l, Interior l → ∀ f r, Shot m l f r →
       (f r = 1 ↔ x < l) ∧
       (f r < 1-m.b*m.p*l ↔ l < x) ∧
       (f r = 1-m.b*m.p*l ↔ l = x)) ∧
    ∀ signal, (∀ l, Interior l → ∃ f r, Shot m l f r ∧
       signal l = f r - (1-m.b*m.p*l)) → Converges signal x

end Card
