import Mathlib.Basic.Real.Basic

/-! Chen, Liew and Shao, arXiv:2102.06384v2, Definition 1 and §VII.B.
A single observed three-state arm. True means observe and pay the charge. -/
noncomputable section
namespace Monitor

structure Vec where
  x : ℝ
  y : ℝ
  z : ℝ

def Valid (b : Vec) : Prop :=
  0 ≤ b.x ∧ 0 ≤ b.y ∧ 0 ≤ b.z ∧ b.x + b.y + b.z = 1

def Positive (b : Vec) : Prop := Valid b ∧ 0 < b.x ∧ 0 < b.y ∧ 0 < b.z

def A : Vec := ⟨2/100,27/100,71/100⟩
def B : Vec := ⟨88/100,2/100,10/100⟩
def C : Vec := ⟨98/100,1/100,1/100⟩

def dot (b h : Vec) := b.x * h.x + b.y * h.y + b.z * h.z

/-- The transition matrix has rows A, B and C. Beliefs are row vectors. -/
def advance (b : Vec) : Vec :=
  ⟨b.x * A.x + b.y * B.x + b.z * C.x,
   b.x * A.y + b.y * B.y + b.z * C.y,
   b.x * A.z + b.y * B.z + b.z * C.z⟩

def H (b : Vec) := 1 - dot b b

def mix (u v : Vec) (t : ℝ) : Vec :=
  ⟨t*u.x+(1-t)*v.x, t*u.y+(1-t)*v.y, t*u.z+(1-t)*v.z⟩

def Concave : Prop :=
  ∀ u v : Vec, Valid u → Valid v → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    t * H u + (1-t) * H v ≤ H (mix u v t)

abbrev Policy := Vec → Bool

/-- Expected cumulative cost. Passive prediction costs no service charge.
Observation reveals the current state and gives the corresponding row next. -/
def cost (p : ℝ) (π : Policy) : ℕ → Vec → ℝ
  | 0 => fun _ => 0
  | n+1 => fun b => H b + if π b then
        p + b.x * cost p π n A + b.y * cost p π n B + b.z * cost p π n C
      else cost p π n (advance b)

/-- The expected long-run average cost has limsup at most d. -/
def Cap (p : ℝ) (π : Policy) (b : Vec) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → cost p π n b ≤ n * (d + ε)

/-- The actual limit, with the common positive horizon cleared. -/
def Average (p : ℝ) (π : Policy) (b : Vec) (d : ℝ) : Prop :=
  Cap p π b d ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n * (d-ε) ≤ cost p π n b

/-- The local constancy requirement on page 6 at every equilibrium belief.
We use an open coordinate box relative to the simplex. -/
def Regular (π : Policy) : Prop :=
  ∀ b, Valid b → advance b = b → ∃ δ : ℝ, 0 < δ ∧
    ∀ w, Valid w → |w.x - b.x| < δ → |w.y - b.y| < δ → |w.z - b.z| < δ → π w = π b

/-- A necessary condition on an optimal policy. We only compare against
admissible stationary rules with a genuine limiting cost from every belief. -/
def Best (p : ℝ) (π : Policy) : Prop :=
  ∀ f, Regular f → ∀ d, (∀ b, Valid b → Average p f b d) → ∀ b, Valid b → Cap p π b d

/-- Passive sets of optimal stationary rules expand with the service price.
We allow any choice among optimal rules. -/
def Nested : Prop :=
  ∃ f : ℝ → Policy, (∀ p, 0 < p → Best p (f p)) ∧
    ∀ p q : ℝ, 0 < p → p < q → ∀ b, Valid b → f p b = false → f q b = false

def focus : Vec := advance (advance C)

/-- Uniform achievable upper bound, with a compulsory action for any policy
meeting this bound even from one initial belief. -/
def Forces (p : ℝ) (a : Bool) : Prop :=
  ∃ f : Policy, Regular f ∧ ∃ d : ℝ, (∀ b, Valid b → Average p f b d) ∧
    ∀ π b, Valid b → Cap p π b d → π focus = a

def Claim : Prop :=
  Positive A ∧ Positive B ∧ Positive C ∧ Concave ∧ (∀ b, Valid b → 0 ≤ H b) ∧
    Valid focus ∧ Forces (43/200) false ∧ Forces (47/200) true ∧ ¬ Nested

end Monitor
