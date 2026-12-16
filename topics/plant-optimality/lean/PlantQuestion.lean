import PlantBase

/-! Separate statement of counterexamples to (25), in the scalar case.
The nominal and true state updates are both f. Only the output map differs.
A single log of states, measurements, controller variables and horizon solves
must work for three different plants. -/
namespace Economic
noncomputable section
open Finset Filter Topology

def equilibrium (p : ℝ → ℝ) (x u y : ℝ) : Prop :=
  x = f x u ∧ y = p x ∧ g y u ≤ 0

/-- Problem (1), with uniqueness of the minimizing triple. -/
def TrueOpt (p : ℝ → ℝ) (v : ℝ) : Prop :=
  equilibrium p v v (p v) ∧ ∀ x u y, equilibrium p x u y →
    cost (p v) v ≤ cost y u ∧ (cost y u ≤ cost (p v) v → x = v ∧ u = v ∧ y = p v)

/-- Models (13) and (18) with B_d = 0 and C_d = 1. -/
def H (d u : ℝ) := model u + d

def Maps (p : ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ p ∧
  (∀ u y, (∃ x, x = f x u ∧ y = p x) ↔ y = p u) ∧
  (∀ d u y, (∃ x, x = f x u + 0*d ∧ y = model x + 1*d) ↔ y = H d u) ∧
  (∀ u, HasDerivAt p (deriv p u) u) ∧ ∀ d u, HasDerivAt (H d) 1 u

/-- The constraint g = -1 has zero multiplier. The partial derivatives
in (6) include the modified output of (23d). -/
def lag (b : Data) (l x u : ℝ) := cost (out b x u) u + l * f x u

def NCO (b : Data) (x u l next : ℝ) : Prop :=
  HasDerivAt (fun s => lag b next s u) l x ∧
  HasDerivAt (fun v => lag b next x v) 0 u

def Adjoint (b : Data) (N : ℕ) (p : Plan) : Prop :=
  HasDerivAt (fun x => b.L * x) (p.lam N) (p.x N) ∧
  ∀ i < N, NCO b (p.x i) (p.u i) (p.lam i) (p.lam (i+1))

def steady (b : Data) (x u l : ℝ) : Prop :=
  x = f x u ∧ g (out b x u) u ≤ 0 ∧ NCO b x u l l ∧
  (x,u) ∈ interior {r : ℝ × ℝ | g (model r.1) r.2 ≤ 0} ∧
  ∀ w v, w = f w v → g (out b w v) v ≤ 0 →
    cost (out b x u) u ≤ cost (out b w v) v ∧
    (cost (out b w v) v ≤ cost (out b x u) u → w = x ∧ v = u)

/-- Uniform, exact form of the turnpike count on p. 13585.
At most two stage indices can differ at all, regardless of tolerance. -/
def Turnpike : Prop :=
  ∀ d m v : ℝ, ∃ x u l : ℝ, ∀ w L : ℝ,
    let b : Data := ⟨w,d,m,v,L⟩
    steady b x u l ∧ ∀ N : ℕ,
      (∃ p, Optimal b N p ∧ Adjoint b N p) ∧
      ∀ p, Optimal b N p → Adjoint b N p →
        ((range N).filter fun i => p.x i ≠ x ∨ p.u i ≠ u ∨ p.lam i ≠ l).card ≤ 2

/-- Measurements and predictions at a sampling time. x,d are the prior
augmented-model predictions. b holds the two estimates w,d, the modifier
m, and the input v and adjoint L estimates used in the solve. -/
structure Frame where
  plant : ℝ
  y : ℝ
  x : ℝ
  d : ℝ
  b : Data
  p : Plan
  grad : ℝ

def err (r : Frame) := r.y - (model r.x + 1*r.d)

def Update (P : ℝ → ℝ) (σ : ℝ) (N : ℕ) (r s : Frame) : Prop :=
  r.y = P r.plant ∧
  r.b.w = r.x + 0*err r ∧ r.b.d = r.d + 1*err r ∧
  Optimal r.b N r.p ∧ Adjoint r.b N r.p ∧
  s.plant = f r.plant (r.p.u 0) ∧
  s.x = f r.b.w (r.p.u 0) + 0*r.b.d ∧ s.d = r.b.d ∧
  s.b.v = r.p.u (N/2) ∧ s.b.L = r.p.lam (N/2) ∧
  HasDerivAt P r.grad r.b.v ∧
  s.b.m = (1-σ)*r.b.m + σ*(r.grad - deriv (H r.b.d) r.b.v)

def Run (P : ℝ → ℝ) (σ : ℝ) (N : ℕ) (r : ℕ → Frame) : Prop :=
  (r 0).plant = 0 ∧ (r 0).x = 0 ∧ (r 0).d = 0 ∧ (r 0).b.d = 0 ∧
  (r 0).b.m = 0 ∧ (r 0).b.v = 0 ∧ (r 0).b.L = 0 ∧
  ∀ k, Update P σ N (r k) (r (k+1))

def Settles (r : ℕ → Frame) : Prop :=
  (∀ k ≥ 1, r k = r 1) ∧
  Tendsto (fun k => (r k).plant) atTop (𝓝 1) ∧
  Tendsto (fun k => (r k).y) atTop (𝓝 1) ∧
  Tendsto (fun k => (r k).p.u 0) atTop (𝓝 1) ∧
  Tendsto (fun k => (r k).b.v) atTop (𝓝 1) ∧
  Tendsto (fun k => (r k).b.L) atTop (𝓝 1) ∧
  (∀ k ≥ 1, steady (r k).b 1 1 1 ∧ out (r k).b 1 1 = 1)

/-- Necessary plant equalities of (25), restricting the conclusion to
the applied input and measured output. Failure of either suffices. -/
def CorrectLimit (P : ℝ → ℝ) (r : ℕ → Frame) : Prop :=
  ∃ v, TrueOpt P v ∧ Tendsto (fun k => (r k).p.u 0) atTop (𝓝 v) ∧
    Tendsto (fun k => (r k).y) atTop (𝓝 (P v))

def Fails (P : ℝ → ℝ) (a : ℝ) (r : ℕ → Frame) : Prop :=
  TrueOpt P 2 ∧ a < value P 1 - value P 2 ∧
  (¬ Tendsto (fun k => (r k).p.u 0) atTop (𝓝 2)) ∧
  (¬ Tendsto (fun k => (r k).y) atTop (𝓝 (P 2))) ∧ ¬ CorrectLimit P r

/-- A family indexed by an arbitrary requested gap a. Every even horizon
at least four works for each fixed triple of polynomial plants. -/
def Counterexamples : Prop :=
  Turnpike ∧ Maps model ∧ TrueOpt model 1 ∧
  ∀ a : ℝ, 1 ≤ a → Maps (peak a) ∧ Maps (flat a) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, x ≠ 1 → |x-1| < δ → value (peak a) x < value (peak a) 1) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, x ≠ 1 → |x-1| < δ → value (flat a) 1 < value (flat a) x) ∧
    ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ n : ℕ, 2 ≤ n → ∃ r : ℕ → Frame,
      Run model σ (2*n) r ∧ Run (peak a) σ (2*n) r ∧ Run (flat a) σ (2*n) r ∧
      (∀ k, deriv (deriv (flat a)) (r k).b.v = deriv (deriv model) (r k).b.v) ∧
      Settles r ∧ CorrectLimit model r ∧ Fails (peak a) a r ∧ Fails (flat a) a r

end
end Economic
