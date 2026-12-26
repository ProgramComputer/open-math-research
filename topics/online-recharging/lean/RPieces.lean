import RSplit
import RBox
import RRatio

/-! The offline values and both sides of every factor test have
finite piecewise affine representations on the demand box. -/
noncomputable section
namespace Recharge
open Test

variable {p : Box} {z : Test} {v : Path → Path}

lemma pw_price (hv : ∀ i, i < p.n → PW p (fun d => v d i)) (hz : z ∈ checks p p.n) :
    PW p (fun d => z.cost (v d)) := by
  apply Test.induction (p:=p) (fun a => PW p (fun d => a.cost (v d))) _ _ _ hz
  · exact pw_const Known.zero
  · exact hv
  · intro i hi a ha b hb
    simp only [grow,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl
    · exact ha.add (hv _ hi)
    · exact ha.add ((hv _ hi).scale (known_eff hi))
    · exact ha

lemma pw_max_list {α : Type} (f : Path → α → ℝ) (l : List α)
    (hf : ∀ a ∈ l, PW p (fun d => f d a)) : PW p (fun d => big (f d) 0 l) := by
  induction l with
  | nil => exact pw_const Known.zero
  | cons a l ih =>
    exact (hf a (List.mem_cons_self ..)).max (ih (fun x hx => hf _ (List.mem_cons_of_mem _ hx)))

lemma pw_finish (p : Box) (i j : ℕ) (hj : j < p.n) :
    PW p (fun d => finish p d i j) := by
  by_cases k : j ≤ i
  · simpa [finish,k] using pw_coord hj
  · simpa [finish,k] using pw_const (Grid.low p j hj)

lemma pw_demand (p : Box) (i : ℕ) : PW p (fun d => lowD p d i) := by
  suffices ∀ t, t ≤ p.n → PW p (fun d => peak (finish p d i) t) from this _ le_rfl
  intro t
  induction t with
  | zero => exact fun _ => pw_const Known.zero
  | succ t ih => exact fun ht =>
      (ih (Nat.le_of_succ_le ht)).max (pw_finish p i t ht)

lemma pw_value (p : Box) (i : ℕ) : PW p (fun d => lowV p d i) := by
  simp only [lowV,price_formula,bill]
  apply pw_max_list
  intro a ha
  have h := pw_price (v:=fun d => finish p d i) (pw_finish p i) ha
  simpa only [unitPrice,div_eq_inv_mul] using
    (h.sub (pw_const (known_budget ha))).scale (known_weight ha).inv


lemma pw_num (g : Goal) (hz : z ∈ checks p p.n) : PW p (num p g z) := by
  cases g with
  | cost =>
    exact (pw_price (v:=fun d => d) (fun _ hi => pw_coord hi) hz).sub
      (pw_const (known_budget hz))
  | saving =>
    exact pw_price (v:=fun d i => lowD p d i - lowV p d i)
      (fun i _ => (pw_demand p i).sub (pw_value p i)) hz

lemma pw_den (g : Goal) (hz : z ∈ checks p p.n) : PW p (den p g z) := by
  cases g with
  | cost => exact pw_price (v:=lowV p) (fun i _ => pw_value p i) hz
  | saving =>
    exact (pw_const (known_budget hz)).add (pw_price (v:=fun d i => lowD p d i - d i)
      (fun i hi => (pw_demand p i).sub (pw_coord hi)) hz)

lemma finite_test (g : Goal) (hz : z ∈ checks p p.n) :
    Suffices p (Allowed p) (num p g z) (den p g z) :=
  ((pw_num g hz).both (pw_den g hz) _).sufficesFor (box_cell p)

end Recharge
