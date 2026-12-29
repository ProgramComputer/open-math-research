import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Gonczarowski, Kehne, Procaccia, Schiffer and Zhang, NeurIPS 2023, §6.3.
Ranks start at one. Welfare is the expectation of the sum of the
ranked utilities, conditional on the given profile. -/

noncomputable section
namespace Vote

structure Profile (n m : ℕ) where
  rank : Fin n → Fin m → ℕ
  valid : ∀ i x, 1 ≤ rank i x ∧ rank i x ≤ m
  once : ∀ i j, 1 ≤ j → j ≤ m → ∃! x, rank i x = j

/-- A law supplies Pr[utility ≥ t] on (0,1]. Values elsewhere are unused.
The conclusions hold even without a continuity convention at atoms. -/
structure Law where
  tail : ℝ → ℝ
  good : ∀ t, 0 ≤ tail t ∧ tail t ≤ 1
  decreasing : Antitone tail

/-- Probability that at least r out of m independent draws reach a
given level, when each draw reaches it with probability p. -/
def reach (p : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _+1 => 0
  | m+1, r+1 => p * reach p m r + (1-p) * reach p m (r+1)

variable {n m : ℕ}

def above (P : Profile n m) (x : Fin m) (p : ℝ) : ℝ :=
  ∑ i, reach p m (P.rank i x)

/-- Expected sum after rounding each utility down to a multiple of 1/N.
Each of the N positive levels contributes 1/N whenever reached. -/
def rounded (P : Profile n m) (x : Fin m) (D : Law) (N : ℕ) : ℝ :=
  (∑ j ∈ Finset.range N, above P x (D.tail (((j:ℝ)+1)/N))) / N

/-- Expectation by lower simple functions. At resolution N ≥ 1 the
pointwise error in total welfare is at most n/N. The term N=0 is zero. -/
def welfare (P : Profile n m) (x : Fin m) (D : Law) : ℝ :=
  sSup (Set.range (rounded P x D))

def top (P : Profile n m) (x : Fin m) : ℕ :=
  (Finset.univ.filter (fun i => P.rank i x = 1)).card

def plurality (P : Profile n m) (x : Fin m) : Prop :=
  ∀ y, top P y ≤ top P x

def safe (P : Profile n m) (x : Fin m) (c : ℝ) : Prop :=
  ∀ (D : Law) (y : Fin m), c * welfare P y D ≤ welfare P x D

def baseline (n m : ℕ) : ℝ := max (1 / (n:ℝ)) (1 / (m:ℝ))

def delta (m : ℕ) : ℝ := (1/2:ℝ)^(m-1)/m

/-- The uniform guarantee and its pointwise improvement, and a strict
separation of the best rule from plurality at one particular size. -/
def Claim : Prop :=
  (∀ n m, 2 ≤ n → 2 ≤ m →
    (1+delta m/n)*baseline n m > baseline n m ∧
    ∀ (P : Profile n m), (∃ x, plurality P x) ∧
      ∀ x, plurality P x → safe P x ((1+delta m/n)*baseline n m)) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ c : ℝ, 1 / (n:ℝ) < c →
    ∃ M > n, ∀ m ≥ M, ∃ P : Profile n m, ∀ x, ¬safe P x c) ∧
  (∀ P : Profile 9 3, ∃ x, safe P x (3/4)) ∧
  (∃ P : Profile 9 3, (∀ x, plurality P x → ¬safe P x (3/4)) ∧
    ∀ c : ℝ, 3/4 < c → ∀ x, ¬safe P x c)

end Vote
end
