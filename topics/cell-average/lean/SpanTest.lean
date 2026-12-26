import FiniteRank
import Coefficients

noncomputable section
namespace CellAverage
open Finset

abbrev Index := Sigma (fun _ : ℕ => ℕ)
def basis (k : ℕ) : Finset Index :=
  (range (k+1)).sigma fun i => range (k+1-i)

theorem mem_basis (k : ℕ) (z : Index) : z ∈ basis k ↔ z.1+z.2 ≤ k := by
  simp only [basis,mem_sigma,mem_range]
  omega

theorem card_basis (k : ℕ) : 2 * (basis k).card = (k+1)*(k+2) := by
  simp only [basis,card_sigma,card_range]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have e : ∑ i ∈ range (k+1), (k+1+1-i) = ∑ i ∈ range (k+1), (k+1-i+1) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      omega
    rw [e,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
    have a : k+1+1-(k+1) = 1 := by omega
    rw [a,mul_add,mul_add,ih]
    ring

theorem Degree.expand_index {k : ℕ} {p : Poly} (hp : Degree k p) (w : Table) :
    p w = ∑ z ∈ basis k, coeff p z.1 z.2 * w z.1 z.2 := by
  unfold basis
  rw [sum_sigma]
  exact (hp.expand w).symm

variable {I : Type}
def Independent (s : Finset I) (f : I → Poly) : Prop :=
  ∀ u : I → ℝ, (∀ w : Table, ∑ i ∈ s, u i * f i w = 0) → ∀ i ∈ s, u i = 0

theorem row_expansion {k : ℕ} {s : Finset I} {f : I → Poly} (d : ∀ i ∈ s, Degree k (f i))
    (u : I → ℝ) (w : Table) :
    ∑ i ∈ s, u i * f i w =
    ∑ z ∈ basis k, (∑ i ∈ s, u i * coeff (f i) z.1 z.2) * w z.1 z.2 := by
  simp only [sum_mul,mul_assoc]
  rw [sum_comm (s:=basis k)]
  apply sum_congr rfl
  intro i hi
  rw [(d i hi).expand_index w,mul_sum]

theorem vanishing_functional {s : Finset I} {f : I → Poly} {k : ℕ} (ds : s.card = (basis k).card)
    (d : ∀ i ∈ s, Degree k (f i)) (b : Independent s f)
    (w : Table) (h : ∀ i ∈ s, f i w = 0) (z : Index) (hz : z ∈ basis k) :
    w z.1 z.2 = 0 := by
  classical
  let A (i : I) (z : Index) := coeff (f i) z.1 z.2
  have lt : ((basis k).erase z).card < s.card := by
    rw [ds]
    exact card_erase_lt_of_mem hz
  obtain ⟨u,⟨i,hi,ne⟩,g⟩ := null_vector s _ A lt
  have eq (v : Table) :
      ∑ j ∈ s, u j * f j v = (∑ j ∈ s, u j * A j z) * v z.1 z.2 := by
    rw [row_expansion d, sum_eq_single_of_mem z hz]
    intro p hp a
    exact mul_eq_zero_of_left (g p (mem_erase.mpr ⟨a,hp⟩)) _
  have aux : ∑ j ∈ s, u j * f j w = 0 :=
    sum_eq_zero (fun j hj => by rw [h j hj,mul_zero])
  rw [eq] at aux
  rcases mul_eq_zero.mp aux with c|c
  · exfalso
    apply ne
    exact b u (by intro v;rw [eq,c,zero_mul]) i hi
  exact c

end CellAverage
