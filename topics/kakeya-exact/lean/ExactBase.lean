import GaugeDefs

noncomputable section
namespace ExactGauge

abbrev Pt := ℝ × ℝ

def depth (j : ℕ) : ℕ := 3^j

def meshes (j : ℕ) : ℝ := (2:ℝ)^(9 * depth j)
def bot (j : ℕ) : ℝ := 1 / meshes j
def top (j : ℕ) : ℝ := 1 / (2:ℝ)^(3 * depth j)

def Near (p c : Pt) (r : ℝ) : Prop := |p.1 - c.1| ≤ r ∧ |p.2 - c.2| ≤ r

def Box (s : Set Pt) (h : ℝ → ℝ) (δ C : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → Pt) (d : ι → ℝ),
    (∀ i, 0 < d i ∧ d i ≤ δ) ∧
    (∀ p ∈ s, ∃ i, Near p (c i) (d i)) ∧
    (∑ i, h (d i)) ≤ C

def Fine (s : Set Pt) (h : ℝ → ℝ) (δ C : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → Pt) (d : ι → ℝ),
    (∀ i, 0 < d i ∧ d i ≤ δ) ∧
    (∀ p ∈ s, ∃ i, Near p (c i) (d i / 4)) ∧
    (∑ i, h (d i)) ≤ C

abbrev Samples (N : ℕ) := Fin N × Fin N

def pixel (T : ℝ) (p : Pt) : ℤ × ℤ := (⌊T*p.1⌋, ⌊T*p.2⌋)

def Racing (N : ℕ) (p : Samples N → Pt) : Prop :=
  ∀ j : Fin N, ∃ a b : ℝ, ∀ i : Fin N,
    (p (j,i)).1 = a + (i.val:ℝ)/(2*N) ∧
    (p (j,i)).2 = b + ((j.val:ℝ)/N) * (p (j,i)).1

def energy (N : ℕ) (p : Samples N → Pt) (T : ℝ) : ℝ :=
  ∑ x : Samples N, ∑ y : Samples N,
    if pixel T (p x) = pixel T (p y) then (1:ℝ) else 0

def Incidence : Prop :=
  ∀ (N m : ℕ) (p : Samples N → Pt), 0 < N → 2^m ≤ N → Racing N p →
    energy N p ((2:ℝ)^m) * ((2:ℝ)^m)^2 ≤
      1000000 * ((m:ℝ)+1) * (N:ℝ)^4

end ExactGauge
