import CardinalRule

noncomputable section
namespace CellAverage
open Finset

variable {p q b : Poly} {k n : ℕ}

/-- A shift by a monomial. -/
def shiftBy (p : Poly) (z : Index) : Poly := fun w => p (fun i j => w (i+z.1) (j+z.2))

theorem Degree.shiftBy (hp : Degree k p) (z : Index) :
    Degree (k + (z.1 + z.2)) (CellAverage.shiftBy p z) := by
  induction hp with
  | zero => exact .zero
  | step i j a h _ ih => exact .step _ _ a (by omega) ih

theorem Degree.val_shiftBy (hp : Degree k p) (z : Index) (x y : ℝ) :
    val (CellAverage.shiftBy p z) x y = val p x y * (x^z.1 * y^z.2) := by
  induction hp with
  | zero => simp [CellAverage.shiftBy,val]
  | step i j a _ _ ih =>
    dsimp only [CellAverage.shiftBy,val] at ih ⊢
    rw [ih,pow_add,pow_add]
    ring

def constraints (n : ℕ) := (basis n).disjSum (basis (n-1))
def rows (q b : Poly) : Index ⊕ Index → Poly := Sum.elim (shiftBy q) (shiftBy b)

theorem constraints_dim (hn : 0 < n) :
    (constraints n).card + n*(n+1) = (basis (2*n)).card := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [constraints,Nat.succ_sub_one,card_disjSum]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [mul_add,mul_add,card_basis,card_basis,card_basis]
  simp only [Nat.succ_eq_add_one]
  ring

theorem constraints_degree (dq : Degree n q) (db : Degree (n+1) b) (hn : 0 < n)
    (i : Index ⊕ Index) (hi : i ∈ constraints n) : Degree (2*n) (rows q b i) := by
  rcases mem_disjSum.mp hi with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
  · have := (mem_basis _ _).mp hz
    exact (dq.shiftBy z).mono (by omega)
  have := (mem_basis _ _).mp hz
  exact (db.shiftBy z).mono (by omega)

theorem constraints_zero (dq : Degree n q) (db : Degree (n+1) b)
    {x y : ℝ} (hq : val q x y = 0) (hb : val b x y = 0)
    (i : Index ⊕ Index) : val (rows q b i) x y = 0 := by
  rcases i with z|z
  · exact (dq.val_shiftBy z x y).trans (by rw [hq,zero_mul])
  exact (db.val_shiftBy z x y).trans (by rw [hb,zero_mul])

end CellAverage
