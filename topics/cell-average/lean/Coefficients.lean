import AreaDefinite

noncomputable section
namespace CellAverage
open Finset

def entry (i : ℕ) (j : ℕ) := if j = i then (1:ℝ) else 0
def coeff (p : Poly) : Table := fun i j => p (fun r s => entry i r * entry j s)
def build (n : ℕ) (A : Table) : Poly :=
  fun w => ∑ i ∈ range (n+1), ∑ j ∈ range (n+1-i), A i j * w i j

variable {n : ℕ} {p : Poly}

theorem Degree.expand (hp : Degree n p) (w : Table) :
    build n (coeff p) w = p w := by
  induction hp with
  | zero => simp [build,coeff]
  | step i j a d p ih =>
    unfold build coeff at ih ⊢
    simp only [add_mul,sum_add_distrib,ih]
    congr 1
    have hi : i ∈ range (n+1) := mem_range.mpr (by omega)
    have hj : j ∈ range (n+1-i) := mem_range.mpr (by omega)
    rw [sum_eq_single_of_mem i hi]
    · rw [sum_eq_single_of_mem j hj]
      · simp [entry]
      · intro b _ hb
        simp [entry,Ne.symm hb]
    · intro b _ hb
      simp [entry,Ne.symm hb]

theorem build_coeff (A : Table) (i j : ℕ) (d : i+j ≤ n) :
    coeff (build n A) i j = A i j := by
  unfold coeff build
  have hi : i ∈ range (n+1) := mem_range.mpr (by omega)
  have hj : j ∈ range (n+1-i) := mem_range.mpr (by omega)
  rw [sum_eq_single_of_mem i hi]
  · rw [sum_eq_single_of_mem j hj]
    · simp [entry]
    · intro b _ hb
      simp [entry,hb]
  · intro b _ hb
    simp [entry,hb]

theorem Degree.summation (s : Finset ℕ) (f : ℕ → Poly)
    (h : ∀ i ∈ s, Degree n (f i)) : Degree n (fun w => ∑ i ∈ s, f i w) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Degree.zero
  | @insert i s d ih =>
    simp only [sum_insert d]
    exact (h i (mem_insert_self _ _)).plus (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem build_degree (n : ℕ) (A : Table) : Degree n (build n A) := by
  unfold build
  apply Degree.summation (range (n+1))
    (fun i w => ∑ j ∈ range (n+1-i), A i j * w i j)
  intro i hi
  apply Degree.summation (range (n+1-i)) (fun j w => A i j * w i j)
  intro j hj
  have d := mem_range.mp hj
  simpa only [add_zero] using
    (Degree.step i j (A i j) (by omega : i+j ≤ n) Degree.zero)

end CellAverage
