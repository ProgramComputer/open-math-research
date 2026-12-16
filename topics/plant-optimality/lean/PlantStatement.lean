import PlantQuestion

/-! Include the stability test for the feedback variables in the specification.
Here the initial controller state can be perturbed. -/
namespace Economic

def Geometric (P : ℝ → ℝ) : Prop :=
  ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∃ ε : ℝ, 0 < ε ∧
    ∀ n : ℕ, 2 ≤ n → ∀ r : ℕ → Frame,
    (∀ k, Update P σ (2*n) (r k) (r (k+1))) →
    |(r 0).b.v-1| ≤ ε → |(r 0).b.m| ≤ ε →
    ∀ k : ℕ, |(r k).b.v-1| ≤ (1-σ/2)^k * ε ∧ |(r k).b.m| ≤ (1-σ/2)^k * ε

/-- Apply (13)–(15) to nominal data with constant true offset d.
Use (x,d) for the true augmented state, (w,e) for its prediction. -/
def observe (x d w e u : ℝ) : ℝ × ℝ :=
  let residual := model x + 1*d - (model w + 1*e)
  let wc := w + 0*residual
  let ec := e + 1*residual
  (f wc u + 0*ec, ec)

def Deadbeat : Prop := ∀ x d w e u v : ℝ,
  let next := observe x d w e u
  next = (f x u, d + (x-w)) ∧
  observe (f x u) d next.1 next.2 v = (f (f x u) v, d)

def Claim : Prop := Deadbeat ∧ Counterexamples ∧ ∀ a : ℝ, 1 ≤ a → Geometric (flat a)

end Economic
