import Prices
import Draw

noncomputable section
open Finset
open scoped Classical
namespace PairSearch

variable {s u : Finset ℕ} {c l : ℕ → ℝ} {x i j : ℕ} {p : Play}

def promote (q : Ranking) (A : ℕ → Prop) : Ranking where
  lt i j := (A i ∧ ¬ A j) ∨ ((A i ↔ A j) ∧ q.lt i j)
  irrefl i := by simp [q.irrefl]
  trans := by
    intro i j k hij hjk
    rcases hij with h|h <;> rcases hjk with g|g
    · exact (h.2 g.1).elim
    · exact .inl ⟨h.1,fun a => h.2 (g.1.mpr a)⟩
    · exact .inl ⟨h.1.mpr g.1,g.2⟩
    exact .inr ⟨h.1.trans g.1,q.trans h.2 g.2⟩
  total := by
    intro i j hij
    by_cases a : A i ↔ A j
    · rcases q.total hij with h|h
      · exact .inl (.inr ⟨a,h⟩)
      exact .inr (.inr ⟨a.symm,h⟩)
    by_cases h : A i
    · exact .inl (.inl ⟨h,fun g => a ⟨fun _ => g,fun _ => h⟩⟩)
    exact .inr (.inl ⟨by by_contra g; exact a (iff_of_false h g),h⟩)

def flipRank (q : Ranking) : Ranking where
  lt i j := q.lt j i
  irrefl := q.irrefl
  trans h g := q.trans g h
  total h := (q.total h).symm

/-- Delay x until the old prefix with t at least r has failed.
When the first hit is old, x is last in its continuation ranking. -/
def inject (p : Play) (x : ℕ) (t : ℕ → ℝ) (r : ℝ) (q : Ranking) : Play where
  first := promote (promote p.first (· = x)) (fun i => r ≤ t i)
  last i := if i = x then q else promote (p.last i) (· ≠ x)

variable {t : ℕ → ℝ} {r : ℝ} {q : Ranking}

theorem early (tx : t x = 0) (hr : 0 < r) :
    (inject p x t r q).first.lt i x ↔ r ≤ t i := by
  by_cases a : i = x
  · subst i
    rw [tx]
    exact iff_of_false ((inject p x t r q).first.irrefl _) hr.not_ge
  simp [inject,promote,tx,hr.not_ge,a,hr]

theorem late (tx : t x = 0) (hr : 0 < r) (hi : i ≠ x) :
    (inject p x t r q).first.lt x i ↔ t i < r := by
  simp [inject,promote,tx,hr.not_ge,hi,not_le]

def Follows (s : Finset ℕ) (t : ℕ → ℝ) (p : Play) :=
  ∀ i ∈ s, ∀ j ∈ s, p.first.lt i j → t j ≤ t i

theorem injection_order (hx : x ∉ s) (h : Follows s t p)
    (hi : i ∈ s) (hj : j ∈ s) :
    (inject p x t r q).first.lt i j ↔ p.first.lt i j := by
  have a : i ≠ x := fun e => hx (e ▸ hi)
  have b : j ≠ x := fun e => hx (e ▸ hj)
  simp only [inject,promote,a,b,false_and,iff_self,true_and,false_or]
  constructor
  · rintro (⟨y,z⟩|⟨_,g⟩)
    · rcases p.first.total (show i ≠ j from fun e => z (e ▸ y)) with g|g
      · exact g
      exact (z (y.trans (h _ hj _ hi g))).elim
    exact g
  intro e
  by_cases g : r ≤ t j
  · exact .inr ⟨iff_of_true (g.trans (h _ hi _ hj e)) g,e⟩
  by_cases f : r ≤ t i
  · exact .inl ⟨f,g⟩
  exact .inr ⟨iff_of_false f g,e⟩

end PairSearch
end
