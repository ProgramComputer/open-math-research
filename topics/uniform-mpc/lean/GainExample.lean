import GainControl
import Mathlib.Tactic.NormNum

/-! A scalar system with both cost weights equal to one. Compact constraints
apply to the true exosystem signal and to inputs. The data used for prediction
and observation are defined on the whole ambient state space. -/
namespace Gain.Example
noncomputable section

abbrev State := ℝ × ℝ
abbrev Input := Set.Icc (-1 : ℝ) 1
def off : Input := ⟨0, by constructor <;> norm_num⟩
def full : Input := ⟨1, by constructor <;> norm_num⟩
instance input_nonempty : Nonempty Input := ⟨off⟩

def domain := Set.Icc (-1 : ℝ) 0
def signal (w : ℝ) := max w (2*w)
def ref (w : ℝ) := max (-1) (min w 0)
def feed (w : ℝ) := ref w / 2
def fp (p u : ℝ) := p/2 + u
def output (x : State) := x.1 - x.2
def step (x : State) (u : Input) : State := (fp x.1 u, signal x.2)
def loss (x : State) (u : Input) := output x ^ 2 + ((u : ℝ) - feed x.2) ^ 2
def sigma (x : State) := (x.1 - ref x.2) ^ 2

/-- Luenberger update (36) with gain column (0, -3/2). -/
def observe (x z : State) (u : Input) (η : ℝ) : State :=
  ((step z u).1, (step z u).2 - (3/2) * ((output x + η) - output z))

def err (x z : State) := (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2
def store (x z : State) := 36 * (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2

/-- At each time u t is a full plan. Only its initial action is applied. -/
def ClosedLoop (N : ℕ) (x z : ℕ → State) (u : ℕ → ℕ → Input) (η : ℕ → ℝ) : Prop :=
  (∀ t, (x t).2 ∈ domain) ∧
  (∀ t, minimizes step loss N (z t) (u t)) ∧
  (∀ t, x (t+1) = step (x t) (u t 0)) ∧
  (∀ t, z (t+1) = observe (x t) (z t) (u t 0) (η t))

end
end Gain.Example
