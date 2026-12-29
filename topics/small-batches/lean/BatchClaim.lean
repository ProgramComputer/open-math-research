import Mathlib.Data.Nat.Find

/-! The unit-processing-time case of Dobson and Nambimadom, QM 92-03,
§4.1 and the conjecture on printed page 30. Capacity and job data are
positive integers. Lists contain job identifiers, starting at zero. -/

namespace Batching

structure Instance where
  n : ℕ
  families : ℕ
  cap : ℕ
  family : ℕ → ℕ
  volume : ℕ → ℕ
  weight : ℕ → ℕ

abbrev Batch := List ℕ
abbrev Plan := List Batch

/-- Insertion sort with the left item first at ties. -/
def put {α : Type} (before : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if before x y then x :: y :: ys else y :: put before x ys

def orderedBy {α : Type} (xs : List α) (before : α → α → Bool) : List α :=
  xs.foldr (put before) []

namespace Instance

variable (d : Instance)

def small (k : ℕ) : Bool :=
  decide (2 ≤ k ∧ 0 < d.n ∧ 0 < d.cap) &&
  (List.range d.n).all fun j =>
    decide (d.family j < d.families ∧ 0 < d.weight j ∧ 0 < d.volume j ∧
      k * d.volume j < d.cap)

def load (b : Batch) : ℕ := (b.map d.volume).sum

def mass (b : Batch) : ℕ := (b.map d.weight).sum

def legal (b : Batch) : Bool :=
  match b with
  | [] => false
  | i :: js => decide (d.load b ≤ d.cap) && js.all fun j => d.family j == d.family i

/-- The sorted concatenation must give exactly the original list of identifiers. -/
def feasible (p : Plan) : Bool :=
  p.all d.legal && (orderedBy p.flatten (fun i j => decide (i ≤ j)) == List.range d.n)

def place (batches : Plan) (j : ℕ) : Plan :=
  match batches with
  | [] => [[j]]
  | b :: bs =>
      if d.load b + d.volume j ≤ d.cap then (j :: b) :: bs
      else b :: place bs j

def members (f : ℕ) : List ℕ := (List.range d.n).filter fun j => d.family j == f

def pack (f : ℕ) : Plan :=
  let ordered := orderedBy (d.members f) fun i j =>
    decide (d.weight i * d.volume j ≥ d.weight j * d.volume i)
  ordered.foldl d.place []

def sequence (p : Plan) : Plan := orderedBy p fun b c => decide (d.mass b ≥ d.mass c)

def greedy : Plan := d.sequence ((List.range d.families).flatMap d.pack)

def costFrom : ℕ → Plan → ℕ
  | _, [] => 0
  | t, b :: bs => (t + 1) * d.mass b + costFrom (t + 1) bs

def cost (p : Plan) : ℕ := d.costFrom 0 p

def optimal (p : Plan) : Prop :=
  d.feasible p = true ∧ ∀ q, d.feasible q = true → d.cost p ≤ d.cost q

end Instance

def Violation (k n : ℕ) : Prop :=
  ∃ d : Instance, d.n = n ∧ d.small k = true ∧ d.feasible d.greedy = true ∧
    ∃ p, d.optimal p ∧ (k + 4) * d.cost p < (k + 1) * d.cost d.greedy

def Claim : Prop := Violation 3 40 ∧ Violation 7 48

end Batching
