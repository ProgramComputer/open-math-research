import RLinear

/-! A finite formula for the offline minimum and a constant attaining it. -/
noncomputable section
namespace Recharge
open Test

variable {p : Box} {d e q : Path} {c : ℝ}

def big {α : Type} (f : α → ℝ) (initial : ℝ) : List α → ℝ
  | [] => initial
  | a::l => max (f a) (big f initial l)

lemma big_le {α : Type} {f : α → ℝ} {v : ℝ} {l : List α} :
    big f v l ≤ c ↔ v ≤ c ∧ ∀ a ∈ l, f a ≤ c := by
  induction l with
  | nil => simp [big]
  | cons a l ih =>
    simp only [big,max_le_iff,List.forall_mem_cons,ih]
    exact and_left_comm

def unitPrice (d : Path) (z : Test) := (z.cost d - z.budget) / z.weight
def bill (p : Box) (d : Path) := big (unitPrice d) 0 (checks p p.n)

lemma price_le {z : Test} (h : Good p z) (hc : 0 ≤ c) :
    unitPrice d z ≤ c ↔ z.ok (fun i => d i - c) := by
  unfold unitPrice ok
  rw [h.sub d (fun _ => c),h.const]
  rcases (show 0 ≤ z.weight from h.nn (x:=fun _ => 1) (fun _ _ => zero_le_one)).eq_or_lt with hw|hw
  · rw [← hw,div_zero,mul_zero,sub_zero]
    exact iff_of_true hc ((h.zero hw.symm d).trans h.budget_nn)
  · rw [div_le_iff₀ hw]
    constructor <;> intro hh <;> linarith

lemma bill_le : bill p d ≤ c ↔ Feasible p d (fun _ => c) := by
  rw [bill,big_le,feasible_check]
  refine ⟨fun h => ⟨fun _ _ => h.1,fun z hz => ?_⟩,fun h =>
    ⟨h.1 _ p.horizon,fun z hz => ?_⟩⟩
  · exact (price_le (good hz) h.1).mp (h.2 z hz)
  · exact (price_le (good hz) (h.1 _ p.horizon)).mpr (h.2 z hz)

lemma bill_nn (p : Box) (d : Path) : 0 ≤ bill p d :=
  (big_le.mp (show bill p d ≤ bill p d from le_rfl)).1

lemma bill_min (hf : Feasible p d q) (h : peak q p.n ≤ c) : bill p d ≤ c :=
  bill_le.mpr (feasible_mono hf (fun _ _ => le_rfl) (peak_le.mp h).2)

lemma price_formula (p : Box) (d : Path) : optimum p d = bill p d := by
  let S := {v | ∃ q : Path, Feasible p d q ∧ peak q p.n ≤ v}
  have mem : bill p d ∈ S :=
    ⟨fun _ => bill p d,bill_le.mp le_rfl,peak_le.mpr ⟨bill_nn p d,fun _ _ => le_rfl⟩⟩
  have low : ∀ v ∈ S, bill p d ≤ v := fun _ ⟨_,hf,h⟩ => bill_min hf h
  exact le_antisymm (csInf_le ⟨bill p d,low⟩ mem) (le_csInf ⟨_,mem⟩ low)

lemma opt_feasible (p : Box) (d : Path) : Feasible p d (fun _ => optimum p d) := by
  rw [price_formula]
  exact bill_le.mp le_rfl

lemma opt_nn (p : Box) (d : Path) : 0 ≤ optimum p d := by
  rw [price_formula]
  exact bill_nn p d

lemma opt_le_peak (p : Box) (d : Path) : optimum p d ≤ peak d p.n := by
  rw [price_formula]
  exact bill_le.mpr (full_buy p d)

lemma opt_mono (p : Box) (h : ∀ i, i < p.n → d i ≤ e i) : optimum p d ≤ optimum p e := by
  rw [price_formula]
  exact bill_le.mpr (feasible_mono (opt_feasible p e) h (fun _ _ => le_rfl))

end Recharge
