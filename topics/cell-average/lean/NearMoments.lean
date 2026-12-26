import TableCompact
import Mass

noncomputable section
namespace CellAverage
open Finset

theorem Near.norm {f : ℕ → ℝ} {x : ℝ} (h : Near f x) :
    Near (fun n => |f n|) |x| := by
  intro ε he
  obtain ⟨N,v⟩ := h ε he
  exact ⟨N,fun n hn => lt_of_le_of_lt (abs_abs_sub_abs_le _ _) (v n hn)⟩

theorem Near.sum (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (h : ∀ i ∈ s, Near (fun n => f i n) (g i)) :
    Near (fun n => ∑ i ∈ s, f i n) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact Near.const 0
  | @insert i s a ih =>
    simp only [sum_insert a]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Near.triangle {k : ℕ} (f : ℕ → ℕ → ℕ → ℝ) (g : Table)
    (h : ∀ i j, i ≤ k → j ≤ k → Near (fun n => f n i j) (g i j)) :
    Near (fun n => ∑ i ∈ range (k+1), ∑ j ∈ range (k+1-i), f n i j)
      (∑ i ∈ range (k+1), ∑ j ∈ range (k+1-i), g i j) := by
  apply Near.sum (range (k+1)) (fun i n => ∑ j ∈ range (k+1-i), f n i j)
  intro i hi
  have a := mem_range.mp hi
  apply Near.sum _ (fun j n => f n i j)
  intro j hj
  have b := mem_range.mp hj
  exact h i j (by omega) (by omega)

variable {A : ℕ → Table} {B : Table} {k : ℕ}
def CloseTable (k : ℕ) (A : ℕ → Table) (B : Table) : Prop :=
  ∀ i j, i ≤ k → j ≤ k → Near (fun n => A n i j) (B i j)

theorem CloseTable.mass (h : CloseTable k A B) :
    Near (fun n => CellAverage.mass k (A n)) (CellAverage.mass k B) :=
  Near.triangle (fun n i j => |A n i j|) (fun i j => |B i j|)
    fun i j a b => (h i j a b).norm

theorem CloseTable.square (h : CloseTable k A B) (w : Table) :
    Near (fun n => CellAverage.square (build k (A n)) w)
      (CellAverage.square (build k B) w) := by
  unfold CellAverage.square build
  apply Near.triangle (fun n i j => A n i j *
    (∑ r ∈ range (k+1), ∑ s ∈ range (k+1-r), A n r s * w (i+r) (j+s)))
  intro i j a b
  apply (h i j a b).mul
  apply Near.triangle (fun n r s => A n r s * w (i+r) (j+s))
  exact fun r s c d => (h r s c d).mul (Near.const _)

end CellAverage
