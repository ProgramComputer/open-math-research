import SearchClaim
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Max

noncomputable section
open Finset
open scoped Classical
namespace PairSearch

theorem Ranking.asymm (p : Ranking) {i j : ℕ} (h : p.lt i j) : ¬ p.lt j i :=
  fun h' => p.irrefl _ (p.trans h h')

theorem Ranking.first_in (p : Ranking) (s : Finset ℕ) (hne : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, j ≠ i → p.lt i j := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl|he
    · simp
    obtain ⟨i,hi,h⟩ := ih he
    rcases p.total (show a ≠ i from fun e => ha (e.symm ▸ hi)) with h₁|h₂
    · refine ⟨a,mem_insert_self ..,fun j hj hja => ?_⟩
      by_cases hji : j = i
      · exact hji.symm ▸ h₁
      exact p.trans h₁ (h j (mem_of_mem_insert_of_ne hj hja) hji)
    · refine ⟨i,mem_insert_of_mem hi,fun j hj hji => ?_⟩
      rcases mem_insert.mp hj with rfl|g
      · exact h₂
      exact h _ g hji

def standard : Ranking := ⟨(· < ·), Nat.lt_irrefl, Nat.lt_trans,
  fun h => lt_or_gt_of_ne h⟩

variable {s u : Finset ℕ} {c : ℕ → ℝ} {x i j : ℕ} {p : Play}

theorem cost_swap (s : Finset ℕ) (c : ℕ → ℝ) (p : Play) (i j : ℕ) :
    cost s c p i j = cost s c p j i := by
  by_cases hij : i = j
  · rw [hij]
  rcases p.first.total hij with h|h <;> simp [cost,h,p.first.asymm h]

theorem hit_of_first (h : ¬ p.first.lt j i) : cost s c p i j = hit s c p i j := by
  simp [cost,h]

def D (c : ℕ → ℝ) (s : Finset ℕ) := ∑ i ∈ s, c i
def Q (c : ℕ → ℝ) (s : Finset ℕ) := ∑ i ∈ s, (c i)^2
def R (c : ℕ → ℝ) (s : Finset ℕ) := ∑ i ∈ s, (c i)^3
def W (c : ℕ → ℝ) (s : Finset ℕ) := ((D c s)^2 + Q c s) / 2
def J (c : ℕ → ℝ) (s : Finset ℕ) := ((D c s)^3 + 3 * D c s * Q c s + 2 * R c s) / 3
def w (c : ℕ → ℝ) (i j : ℕ) := c i * c j
def L (l : ℕ → ℝ) (i j : ℕ) := max (l i) (l j)
def charge (s : Finset ℕ) (c l : ℕ → ℝ) :=
  mass s (fun i j => w c i j * L l i j)

abbrev Pos (s : Finset ℕ) (c : ℕ → ℝ) := ∀ i ∈ s, 0 < c i
abbrev Desc (s : Finset ℕ) (c : ℕ → ℝ) := ∀ i ∈ s, ∀ j ∈ s, i ≤ j → c j ≤ c i
abbrev Sym (s : Finset ℕ) (f : ℕ → ℕ → ℝ) := ∀ i ∈ s, ∀ j ∈ s, f i j = f j i
abbrev Weights (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :=
  ∀ i ∈ s, ∀ j ∈ s, 0 ≤ f i j ∧ f i j = f j i

theorem mass_insert (hx : x ∉ s) {f : ℕ → ℕ → ℝ} (h : ∀ i ∈ s, f i x = f x i) :
    mass (insert x s) f = mass s f + ∑ i ∈ insert x s, f x i := by
  have e := sum_congr (s₁ := s) (s₂ := s) rfl h
  simp only [mass,sum_insert hx,sum_add_distrib,e]
  ring

theorem mass_w (s : Finset ℕ) (c : ℕ → ℝ) : mass s (w c) = W c s := by
  simp only [mass,w,← mul_sum,← sum_mul, W,D,Q,sq]

theorem mass_mono {f g : ℕ → ℕ → ℝ} (h : ∀ i ∈ s, ∀ j ∈ s, f i j ≤ g i j) :
    mass s f ≤ mass s g := by
  exact div_le_div_of_nonneg_right (add_le_add
    (sum_le_sum fun i hi => sum_le_sum (h i hi))
    (sum_le_sum fun i hi => h i hi i hi)) (by norm_num : (0:ℝ) ≤ 2)

theorem mass_eq {f g : ℕ → ℕ → ℝ} (h : ∀ i ∈ s, ∀ j ∈ s, f i j = g i j) :
    mass s f = mass s g := by
  exact le_antisymm (mass_mono fun i a j b => (h i a j b).le)
    (mass_mono fun i a j b => (h i a j b).ge)

theorem mass_add (s : Finset ℕ) (f g : ℕ → ℕ → ℝ) :
    mass s (fun i j => f i j + g i j) = mass s f + mass s g := by
  simp only [mass,sum_add_distrib]
  ring

theorem mass_scale (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (a : ℝ) :
    mass s (fun i j => f i j * a) = mass s f * a := by
  simp only [mass,← sum_mul]
  ring

theorem D_insert (hx : x ∉ s) : D c (insert x s) = c x + D c s :=
  sum_insert hx

theorem W_insert (hx : x ∉ s) :
    W c (insert x s) = W c s + c x * D c (insert x s) := by
  simp only [W,D,Q,sum_insert hx]
  ring

theorem J_insert (hx : x ∉ s) :
    J c (insert x s) = J c s + c x * W c s +
      c x * (c x * D c (insert x s) + W c (insert x s)) := by
  simp only [W,D,Q,J,R,sum_insert hx]
  ring

end PairSearch
end
