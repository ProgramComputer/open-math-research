import Bills
import Partial

noncomputable section
namespace CutGame
open Part Finset
open scoped Classical

variable {s : Paint}

/-- If two colors occur rarely in both g and b, an ordinary anchor
in g using the third color can reduce its conflicts. -/
theorem scarce (h : Fixed s) (g a b : Part)
    (ng : size g = 400) (na : size a = 400) (nb : size b = 400)
    (eq : ∀ i c, cost s (g,i) c = num s a c + num s b c)
    (x y : Color) (gx : num s g x ≤ 55) (bx : num s b x ≤ 55)
    (gy : num s g y ≤ 55) (by' : num s b y ≤ 55) : x = y := by
  by_contra n
  obtain ⟨z,d⟩ := third n
  have tg := totals d s g
  have ta := totals d s a
  have tb := totals d s b
  obtain ⟨i,hi,r⟩ := uses_iff.mpr (show 0 < num s g z by omega)
  have u := best h g i hi x
  have v := best h g i hi y
  rw [r,eq,eq] at u v
  omega

def keepX (s : Paint) (x : Color) :=
  0 < num s X x ∧ num s Y x + num s Z x = 0

def keepY (s : Paint) (x : Color) :=
  0 < num s Y x ∧ num s X x + num s Z x = 0

def keepZ (s : Paint) (x : Color) :=
  0 < num s Z x ∧ num s X x + num s Y x ≤ 55

theorem assignment (h : Fixed s) :
    ∃ x y z, Three x y z ∧ (∀ a, keepX s a → a = x) ∧
        (∀ a, keepY s a → a = y) ∧ (∀ a, keepZ s a → a = z) := by
  apply extend
  · intro x y u v
    unfold keepX at u v
    apply scarce h Y X Z rfl rfl rfl (billY s) x y <;> omega
  · intro x y u v
    unfold keepY at u v
    apply scarce h X Y Z rfl rfl rfl (billX s) x y <;> omega
  · intro x y u v
    unfold keepZ at u v
    have e : ∀ i c, cost s (X,i) c = num s Z c + num s Y c :=
      fun i c => (billX s i c).trans (Nat.add_comm _ _)
    apply scarce h X Z Y rfl rfl rfl e x y <;> omega
  · intro x u v
    unfold keepX at u
    unfold keepY at v
    omega
  · intro x u v
    unfold keepX at u
    unfold keepZ at v
    omega
  · intro x u v
    unfold keepY at u
    unfold keepZ at v
    omega

theorem core_bound (s : Paint) (i : ℕ) (x : Color) :
    num s X x + num s Y x ≤ cost s (Z,i) x ∧
    cost s (Z,i) x ≤ num s X x + num s Y x + 55 := by
  rw [billZ]
  have up : ∀ g f, someNum s g x f ≤ size g :=
    fun g f => (part_bound s g x f).trans (num_bound s g x)
  have a := up A (fun _ => i < 50)
  have b := up B (fun _ => i < 19)
  have c := up C (fun _ => i < 50)
  have d := up D (fun _ => i < 1)
  have e := up E (fun _ => i < 50)
  simp only [size] at a b c d e
  omega

end CutGame
end
