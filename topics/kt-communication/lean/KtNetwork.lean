import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Two agents on the Euclidean plane. Index i starts at zero and corresponds
to the paper's round i+1. q i counts repetitions after this round. -/
namespace Split
noncomputable section
abbrev V := ℝ × ℝ
abbrev Pair := V × V
abbrev Loss := V → ℝ
abbrev Stream := ℕ → Loss × Loss
abbrev Feedback := ℕ → Pair
abbrev K := ℕ → ℝ → ℝ
def length (x : V) := Real.sqrt (x.1 ^ 2 + x.2 ^ 2)
def blend (a : ℝ) (x y : V) : V :=
  (a*x.1 + (1-a)*y.1, a*x.2 + (1-a)*y.2)
def Valid (f : Loss) (g x : V) : Prop :=
  (∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ y z, f (blend a y z) ≤ a*f y + (1-a)*f z) ∧
  (∀ y z, |f y - f z| ≤ length (y - z)) ∧
  ∀ y, f x + g.1*(y.1-x.1) + g.2*(y.2-x.2) ≤ f y

def mix (z : Pair) : Pair := (blend (3/4) z.1 z.2, blend (3/4) z.2 z.1)
def gossip : ℕ → Pair → Pair
  | 0, z => z
  | i+1, z => mix (gossip i z)
def state (q : ℕ → ℕ) (g : Feedback) : ℕ → Pair
  | 0 => 0
  | i+1 => gossip (q i) (state q g i - g i)
def bet (F : K) (i : ℕ) (z : V) : V :=
  (z.1 * F i (length z) / (i+1 : ℝ), z.2 * F i (length z) / (i+1 : ℝ))
def play (F : K) (q : ℕ → ℕ) (g : Feedback) (i : ℕ) : Pair :=
  (bet F i (state q g i).1, bet F i (state q g i).2)

def Legal (F : K) (q : ℕ → ℕ) (l : Stream) (g : Feedback) : Prop :=
  ∀ i, Valid (l i).1 (g i).1 (play F q g i).1 ∧
       Valid (l i).2 (g i).2 (play F q g i).2

def cost (l : Loss × Loss) (x : Pair) :=
  (l.1 x.1 + l.2 x.1 + l.1 x.2 + l.2 x.2)/4 - (l.1 0 + l.2 0)/2
def regret (F : K) (q : ℕ → ℕ) (l : Stream) (g : Feedback) (T : ℕ) :=
  ∑ i ∈ Finset.range T, cost (l i) (play F q g i)
def symm (x y : ℝ) : Pair := ((x,y),(x,-y))
def line (a b : ℝ) : Loss := fun x => a*x.1 + b*x.2
def kink (X b : ℝ) : Loss := fun x => max (-x.1) (-X + b*x.2)
end
end Split
