import ApportionClaim
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Apportion
noncomputable section

variable {α : Type} {L : Lottery α}

lemma avg_mono {f g : α → ℝ} (h : ∀ x ∈ L.support, f x ≤ g x) :
    avg L f ≤ avg L g :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (L.nonneg x hx)

lemma avg_add (L : Lottery α) (f g : α → ℝ) :
    avg L (fun x => f x + g x) = avg L f + avg L g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

lemma avg_const (L : Lottery α) (c : ℝ) : avg L (fun _ => c) = c := by
  rw [avg, ← Finset.sum_mul, L.mass, one_mul]

lemma one_step {L M : Lottery Profile} (hc : Coupled L M)
    (S : Finset Party) (k : ℕ) : tail M S (k+1) ≤ tail L S k := by
  obtain ⟨J,h₁,h₂,hh⟩ := hc
  unfold tail
  rw [← h₁, ← h₂]
  apply avg_mono
  intro p hp
  obtain ⟨ht,hi⟩ := hh p hp
  have hle : seats Sᶜ p.1 ≤ seats Sᶜ p.2 := Finset.sum_le_sum fun i _ => hi i
  have decomp (x : Profile) : seats S x + seats Sᶜ x = total x :=
    Finset.sum_add_sum_compl S x
  have h : seats S p.2 ≤ seats S p.1 + 1 := by
    have h₁s := decomp p.1
    have h₂s := decomp p.2
    omega
  by_cases h' : k + 1 ≤ seats S p.2
  · simp [h',show k ≤ seats S p.1 by omega]
  · simp [h']
    split <;> norm_num

/-- Iterate the distributional comparison. No joint random seed is needed. -/
lemma earlier {A : ℕ → Lottery Profile}
    (hh : ∀ h, 0 < h → Coupled (A h) (A (h+1))) (S : Finset Party)
    {h : ℕ} (hpos : 0 < h) (k t : ℕ) :
    tail (A (h+t)) S (k+t) ≤ tail (A h) S k := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (one_step (hh (h+t) (by omega)) S (k+t)).trans ih

lemma expected {w : Profile} {h : ℕ} {L : Lottery Profile} (hv : Valid L w h)
    (S : Finset Party) :
    (total w : ℝ) * avg L (fun x => (seats S x : ℝ)) = (h : ℝ) * (seats S w : ℝ) := by
  unfold avg seats
  simp only [Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [avg, Finset.mul_sum] using hv.2 i

lemma tail_bound {w : Profile} {h k : ℕ} {L : Lottery Profile} (hv : Valid L w h)
    {S : Finset Party} (hlo : ∀ x, Quota w h x → k ≤ seats S x) :
    (total w : ℝ) * tail L S (k+1) ≤ (h : ℝ) * (seats S w : ℝ) - (total w : ℝ)*k := by
  have ht : avg L (fun x => (k : ℝ) + if k+1 ≤ seats S x then 1 else 0) ≤
      avg L (fun x => (seats S x : ℝ)) := by
    apply avg_mono
    intro x hx
    split
    · exact_mod_cast (by omega : k+1 ≤ seats S x)
    · rw [add_zero]
      exact_mod_cast hlo x (hv.1 x hx)
  rw [avg_add, avg_const] at ht
  unfold tail
  have hs := mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ total w)
  rw [expected hv S] at hs
  linarith

end
end Apportion
